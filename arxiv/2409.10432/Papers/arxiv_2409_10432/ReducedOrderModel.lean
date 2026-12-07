module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Süleyman Yıldız, Pawan Goyal, Peter Benner,
   "Structure-preserving learning for multi-symplectic PDEs", arXiv:2409.10432 (v1),
   https://arxiv.org/abs/2409.10432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2409_10432.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Papers.arxiv_2409_10432.FullOrderModel

/-!
# Structure-Preserving Reduced-Order Modeling and Multi-Symplectic Conservation Laws

This module formalizes Section 3 (`sec:ROM`) of Yıldız, Goyal, and Benner (`arXiv:2409.10432v1`),
covering:
1. Structure-preserving POD Galerkin projection identities for Kronecker-product multi-symplectic
   operators (`eq:reduced_relation`, `eqn:Ms-proj`, `MS-sd-rom`).
2. Semi-discrete multi-symplectic conservation law (`th:semi-discrete-cons-law`) and symmetry of
   `A_r = L_r D̃ₓ` implying conservation of total symplecticity over time.
3. Semi-discrete elementwise local energy conservation law (`th:semi-discrete-local-energy`),
   zero-sum flux balance, global ROM energy conservation, and a concrete counterexample
   refuting the un-repaired preprint flux formula.
4. Discrete symplectic conservation under the implicit midpoint rule (`eqn: midpoint`) and its
   preservation for any skew-symmetric Operator Inference (OpInf) matrix `D̃ₓ` (Remark).

## Main declarations

- `kronBasis_transpose_mul_self`, `kronBasis_transpose_mul_kronStateMat_mul`,
  `kronBasis_transpose_mul_kronStateMat`, `reducedDiffOp_isSkewSymm`, `reducedKronDiffOp_eq`,
  `reducedKronDiffOp_isSkewSymm`, `kronStateMat_comm_kronSpaceMat`, `mul_kronSpaceMat_isSymm`,
  `galerkin_rom_eq_reduced_multisymplectic`:
  POD projection identities and commutation/symmetry of reduced Kronecker operators.
- `semiDiscrete_multiSymplectic_conservation_law`, `semiDiscrete_total_symplecticity_conserved`:
  semi-discrete multi-symplectic variational identity and total symplecticity conservation.
- `reducedElementEnergy`, `reducedElementEnergyFlux`, `preprintElementEnergyFlux`,
  `semiDiscrete_local_energy_conservation_law`, `semiDiscrete_local_energy_flux_sum_zero`,
  `semiDiscrete_rom_global_energy_conserved`, `preprint_local_energy_flux_counterexample`:
  elementwise and global energy conservation laws for the semi-discrete ROM and counterexample
  to the un-repaired preprint flux expression.
- `implicitMidpoint_discrete_symplectic_conservation`, `implicitMidpoint_symplecticForm_eq`,
  `opInf_learned_rom_is_multisymplectic`:
  discrete multi-symplectic conservation for the implicit midpoint ROM and OpInf models.

## Source correspondence

- `rom.tex` (lines 17–138, Remark at lines 136–138).

## Formalization Notes

- In `rom.tex`, Eq. (3.8) (line 39) and Theorem 2 (lines 79, 85, 87, 89–90) write `S(\hat z_m)` /
  `\nabla_{\tilde z} S((V \tilde z)_m)` for `m = 1, ..., r`, mixing the `N`-node lifted vector
  `ẑ = V z̃ ∈ ℝ^{d·N}` with the `r`-mode index `m`. `semiDiscrete_local_energy_conservation_law`
  resolves this to the elementwise reduced Hamiltonian `S(z̃_m)` on `Fin d → ℝ`, while
  `semiDiscrete_rom_global_energy_conserved` proves global conservation for the full
  Galerkin-projected Hamiltonian `S_full(V z̃)`.
- In `rom.tex`, Theorem 2 (lines 79–81 and 89–90) prints
  `F_m = \sum_{k=1}^r (\tilde D_x)_{m,k} \langle \tilde z_m, L(\tilde D_x \dot{\tilde z})_m \rangle`
  and omits the `1/2` factor inside the derivative bracket.
  `preprint_local_energy_flux_counterexample` exhibits a concrete `2 × 2` system where `F_m` as
  printed fails `E_m'(t) + F_m(t) = 0`, whereas `semiDiscrete_local_energy_conservation_law`
  proves exact conservation with `reducedElementEnergyFlux`.
- In `rom.tex`, Theorem 1 writes 2-forms using exterior wedge products
  `(d\tilde z \wedge M d\tilde z)(ξ, η) = ξᵀ M η - ηᵀ M ξ`; normalizing `ω(ξ, η) = ξᵀ K_r η`
  corresponds to `κ(ξ, η) = ξᵀ (L_r D̃ₓ) η - ηᵀ (L_r D̃ₓ) ξ`, which vanishes identically when
  `L_r D̃ₓ` is symmetric.
-/

public section

namespace Papers.arxiv_2409_10432

open Matrix
open scoped Kronecker

noncomputable section

section PODProjectionIdentities

/-- Orthonormality of `V` lifts to `V = I_d ⊗ₖ V` (`rom.tex`, line 17). -/
theorem kronBasis_transpose_mul_self (d : ℕ) {N r : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1) :
    (kronBasis d V)ᵀ * kronBasis d V = 1 := by
  rw [kronBasis_def, ← kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, Matrix.transpose_one,
    Matrix.one_mul, hV, Matrix.one_kronecker_one]

/-- Galerkin projection preserves Kronecker state matrices: `Vᵀ (K ⊗ₖ I_N) V = K ⊗ₖ I_r`
(`rom.tex`). -/
theorem kronBasis_transpose_mul_kronStateMat_mul {d N r : ℕ}
    (K : Matrix (Fin d) (Fin d) ℝ) {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1) :
    (kronBasis d V)ᵀ * kronStateMat K N * kronBasis d V = kronStateMat K r := by
  rw [kronBasis_def, kronStateMat_def, kronStateMat_def, ← kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hV]

/-- Intertwining identity `Vᵀ (K ⊗ₖ I_N) = (K ⊗ₖ I_r) Vᵀ`
(`rom.tex`). -/
theorem kronBasis_transpose_mul_kronStateMat {d N r : ℕ}
    (K : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) :
    (kronBasis d V)ᵀ * kronStateMat K N = kronStateMat K r * (kronBasis d V)ᵀ := by
  rw [kronBasis_def, kronStateMat_def, kronStateMat_def, ← kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- Galerkin projection `D̃ₓ = Vᵀ D V` preserves skew-symmetry. -/
theorem reducedDiffOp_isSkewSymm {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD : IsSkewSymm D) :
    IsSkewSymm (reducedDiffOp V D) := by
  rw [isSkewSymm_iff, reducedDiffOp_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSkewSymm_iff D).mp hD]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Kronecker-lifted reduced spatial operator factors as `I_d ⊗ₖ (Vᵀ D V)` (`rom.tex`, line 35). -/
theorem reducedKronDiffOp_eq (d : ℕ) {N r : ℕ}
    (V : Matrix (Fin N) (Fin r) ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    reducedKronDiffOp d V D = kronSpaceMat d (reducedDiffOp V D) := by
  rw [reducedKronDiffOp_def, kronBasis_def, kronSpaceMat_def, kronSpaceMat_def,
    reducedDiffOp_def, ← kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul]

/-- Kronecker-lifted reduced spatial operator `D̃ₓ` preserves skew-symmetry. -/
theorem reducedKronDiffOp_isSkewSymm (d : ℕ) {N r : ℕ}
    (V : Matrix (Fin N) (Fin r) ℝ) {D : Matrix (Fin N) (Fin N) ℝ} (hD : IsSkewSymm D) :
    IsSkewSymm (reducedKronDiffOp d V D) := by
  rw [reducedKronDiffOp_eq]
  exact kronSpaceMat_isSkewSymm d (reducedDiffOp_isSkewSymm V hD)

/-- Product `(L ⊗ₖ I_r) (I_d ⊗ₖ D̃ₓ)` simplifies to `L ⊗ₖ D̃ₓ`. -/
theorem kronStateMat_mul_kronSpaceMat {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    kronStateMat L r * kronSpaceMat d Dtilde = L ⊗ₖ Dtilde := by
  rw [kronStateMat_def, kronSpaceMat_def, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- Product `(I_d ⊗ₖ D̃ₓ) (L ⊗ₖ I_r)` simplifies to `L ⊗ₖ D̃ₓ`. -/
theorem kronSpaceMat_mul_kronStateMat {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    kronSpaceMat d Dtilde * kronStateMat L r = L ⊗ₖ Dtilde := by
  rw [kronSpaceMat_def, kronStateMat_def, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Commutation `L_r D̃ₓ = D̃ₓ L_r` of Kronecker state and spatial operators
(`rom.tex`, line 69). -/
theorem kronStateMat_comm_kronSpaceMat {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    kronStateMat L r * kronSpaceMat d Dtilde = kronSpaceMat d Dtilde * kronStateMat L r := by
  rw [kronStateMat_mul_kronSpaceMat, kronSpaceMat_mul_kronStateMat]

/-- Symmetry of `A_r = L_r D̃ₓ` when `L` and `D̃ₓ` are skew-symmetric (`rom.tex`, line 69). -/
theorem mul_kronSpaceMat_isSymm {d r : ℕ}
    {L : Matrix (Fin d) (Fin d) ℝ} {Dtilde : Matrix (Fin r) (Fin r) ℝ}
    (hL : IsSkewSymm L) (hD : IsSkewSymm Dtilde) :
    (kronStateMat L r * kronSpaceMat d Dtilde).IsSymm := by
  rw [Matrix.IsSymm, kronStateMat_mul_kronSpaceMat, ← kroneckerMap_transpose,
    (isSkewSymm_iff L).mp hL, (isSkewSymm_iff Dtilde).mp hD]
  ext p q
  simp only [kroneckerMap_apply, Matrix.neg_apply, neg_mul_neg]

/-- Equivalence between the Galerkin-projected FOM and the reduced
multi-symplectic semi-discrete system. -/
theorem galerkin_rom_eq_reduced_multisymplectic {d N r : ℕ}
    (K L : Matrix (Fin d) (Fin d) ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    (z zt : Fin d × Fin r → ℝ) (gradS : Fin d × Fin N → ℝ)
    (hproj : (kronBasis d V)ᵀ *ᵥ
      (kronStateMat K N *ᵥ (kronBasis d V *ᵥ zt) +
        kronStateMat L N *ᵥ (kronSpaceMat d D *ᵥ (kronBasis d V *ᵥ z))) =
      (kronBasis d V)ᵀ *ᵥ gradS) :
    kronStateMat K r *ᵥ zt + kronStateMat L r *ᵥ (reducedKronDiffOp d V D *ᵥ z) =
      (kronBasis d V)ᵀ *ᵥ gradS := by
  have h1 : (kronBasis d V)ᵀ *ᵥ (kronStateMat K N *ᵥ (kronBasis d V *ᵥ zt)) =
      kronStateMat K r *ᵥ zt := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      kronBasis_transpose_mul_kronStateMat_mul K hV]
  have h2 : (kronBasis d V)ᵀ *ᵥ
      (kronStateMat L N *ᵥ (kronSpaceMat d D *ᵥ (kronBasis d V *ᵥ z))) =
      kronStateMat L r *ᵥ (reducedKronDiffOp d V D *ᵥ z) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      kronBasis_transpose_mul_kronStateMat L V, Matrix.mul_assoc, Matrix.mul_assoc,
      reducedKronDiffOp_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [← h1, ← h2, ← Matrix.mulVec_add]
  exact hproj

end PODProjectionIdentities

section SemiDiscreteMultiSymplecticLaw

/-- **Theorem 1 (`rom.tex`)**:
for skew-symmetric `K`, symmetric reduced Hessian `H(t)`, and two differentiable variational
solutions `ξ, η` of `K_r ξ' + L_r D̃ₓ ξ = H(t) ξ`, the temporal symplectic pairing
`ω(t) = ξ(t)ᵀ K_r η(t)` and spatial boundary flux pairing
`κ(t) = ξ(t)ᵀ (L_r D̃ₓ) η(t) - η(t)ᵀ (L_r D̃ₓ) ξ(t)` satisfy `ω'(t) + κ(t) = 0`. -/
theorem semiDiscrete_multiSymplectic_conservation_law {d r : ℕ}
    {K L : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewSymm K)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    {H : ℝ → Matrix (Fin d × Fin r) (Fin d × Fin r) ℝ} (hH : ∀ t, (H t).IsSymm)
    {ξ ξ' η η' : ℝ → Fin d × Fin r → ℝ}
    (hξ : ∀ t p, HasDerivAt (fun s ↦ ξ s p) (ξ' t p) t)
    (hη : ∀ t p, HasDerivAt (fun s ↦ η s p) (η' t p) t)
    (hvarξ : ∀ t, kronStateMat K r *ᵥ ξ' t +
      kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ ξ t) = H t *ᵥ ξ t)
    (hvarη : ∀ t, kronStateMat K r *ᵥ η' t +
      kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ η t) = H t *ᵥ η t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ symplecticForm (kronStateMat K r) (ξ s) (η s))
      (-(symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (ξ t) (η t) -
        symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (η t) (ξ t))) t := by
  have hd := hasDerivAt_symplecticForm (kronStateMat K r) (hξ t) (hη t)
  have hKr : IsSkewSymm (kronStateMat K r) := kronStateMat_isSkewSymm hK r
  have h1 : symplecticForm (kronStateMat K r) (ξ' t) (η t) =
      -symplecticForm (kronStateMat K r) (η t) (ξ' t) :=
    symplecticForm_neg_of_isSkewSymm hKr _ _
  have hpairξ : symplecticForm (kronStateMat K r) (η t) (ξ' t) +
      symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (η t) (ξ t) =
      symplecticForm (H t) (η t) (ξ t) := by
    have hv := congrArg (fun w ↦ ∑ p, η t p * w p) (hvarξ t)
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Matrix.mulVec_mulVec] using hv
  have hpairη : symplecticForm (kronStateMat K r) (ξ t) (η' t) +
      symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (ξ t) (η t) =
      symplecticForm (H t) (ξ t) (η t) := by
    have hv := congrArg (fun w ↦ ∑ p, ξ t p * w p) (hvarη t)
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Matrix.mulVec_mulVec] using hv
  have hsymH : symplecticForm (H t) (ξ t) (η t) = symplecticForm (H t) (η t) (ξ t) :=
    symplecticForm_eq_of_isSymm (hH t) _ _
  convert hd using 1
  linarith

/-- **Conservation of total symplecticity (`rom.tex`, line 69)**:
when both `L` and `D̃ₓ` are skew-symmetric, `A_r = L_r D̃ₓ` is symmetric, so the spatial flux
term vanishes identically and `d/dt (ξ(t)ᵀ K_r η(t)) = 0`. -/
theorem semiDiscrete_total_symplecticity_conserved {d r : ℕ}
    {K L : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewSymm K) (hL : IsSkewSymm L)
    {Dtilde : Matrix (Fin r) (Fin r) ℝ} (hD : IsSkewSymm Dtilde)
    {H : ℝ → Matrix (Fin d × Fin r) (Fin d × Fin r) ℝ} (hH : ∀ t, (H t).IsSymm)
    {ξ ξ' η η' : ℝ → Fin d × Fin r → ℝ}
    (hξ : ∀ t p, HasDerivAt (fun s ↦ ξ s p) (ξ' t p) t)
    (hη : ∀ t p, HasDerivAt (fun s ↦ η s p) (η' t p) t)
    (hvarξ : ∀ t, kronStateMat K r *ᵥ ξ' t +
      kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ ξ t) = H t *ᵥ ξ t)
    (hvarη : ∀ t, kronStateMat K r *ᵥ η' t +
      kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ η t) = H t *ᵥ η t)
    (t : ℝ) :
    HasDerivAt (fun s ↦ symplecticForm (kronStateMat K r) (ξ s) (η s)) 0 t := by
  have hlaw := semiDiscrete_multiSymplectic_conservation_law hK Dtilde hH hξ hη hvarξ hvarη t
  have hsymA := mul_kronSpaceMat_isSymm (r := r) (d := d) hL hD
  have hzero : -(symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (ξ t) (η t) -
      symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (η t) (ξ t)) = 0 := by
    rw [symplecticForm_eq_of_isSymm hsymA (ξ t) (η t)]
    ring
  rwa [hzero] at hlaw

end SemiDiscreteMultiSymplecticLaw

section SemiDiscreteEnergyConservation

/-- Elementwise semi-discrete local energy `E_m = S(z̃_m) - (1 / 2) ⟨z̃_m, L (D̃ₓ z̃)_m⟩`
(`rom.tex`). -/
@[expose] def reducedElementEnergy {d r : ℕ} (S : (Fin d → ℝ) → ℝ)
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (z : Fin d × Fin r → ℝ) (m : Fin r) : ℝ :=
  S (nodeSlice z m) -
    (1 / 2 : ℝ) * symplecticForm L (nodeSlice z m) (nodeSlice (kronSpaceMat d Dtilde *ᵥ z) m)

theorem reducedElementEnergy_def {d r : ℕ} (S : (Fin d → ℝ) → ℝ)
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    reducedElementEnergy S L Dtilde = fun z m ↦
      S (nodeSlice z m) -
        (1 / 2 : ℝ) * symplecticForm L (nodeSlice z m)
          (nodeSlice (kronSpaceMat d Dtilde *ᵥ z) m) :=
  rfl

@[simp]
theorem reducedElementEnergy_apply {d r : ℕ} (S : (Fin d → ℝ) → ℝ)
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (z : Fin d × Fin r → ℝ) (m : Fin r) :
    reducedElementEnergy S L Dtilde z m =
      S (nodeSlice z m) -
        (1 / 2 : ℝ) * symplecticForm L (nodeSlice z m)
          (nodeSlice (kronSpaceMat d Dtilde *ᵥ z) m) :=
  rfl

/-- Exact elementwise local energy flux
`F_m = (1 / 2) ∑_k (D̃ₓ)_{m,k} (⟨z̃_m, L z̃̇_k⟩ - ⟨z̃̇_m, L z̃_k⟩)`
completing `rom.tex`, Theorem 2. -/
@[expose] def reducedElementEnergyFlux {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (z zt : Fin d × Fin r → ℝ) (m : Fin r) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, Dtilde m k *
    (symplecticForm L (nodeSlice z m) (nodeSlice zt k) -
      symplecticForm L (nodeSlice zt m) (nodeSlice z k))

theorem reducedElementEnergyFlux_def {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    reducedElementEnergyFlux L Dtilde = fun z zt m ↦
      (1 / 2 : ℝ) * ∑ k, Dtilde m k *
        (symplecticForm L (nodeSlice z m) (nodeSlice zt k) -
          symplecticForm L (nodeSlice zt m) (nodeSlice z k)) :=
  rfl

@[simp]
theorem reducedElementEnergyFlux_apply {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (z zt : Fin d × Fin r → ℝ) (m : Fin r) :
    reducedElementEnergyFlux L Dtilde z zt m =
      (1 / 2 : ℝ) * ∑ k, Dtilde m k *
        (symplecticForm L (nodeSlice z m) (nodeSlice zt k) -
          symplecticForm L (nodeSlice zt m) (nodeSlice z k)) :=
  rfl

/-- Un-repaired flux formula printed in `rom.tex` (Theorem 2,
line 80): `∑_k (D̃ₓ)_{m,k} ⟨z̃_m, L (D̃ₓ z̃̇)_m⟩`. -/
@[expose] def preprintElementEnergyFlux {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (z zt : Fin d × Fin r → ℝ) (m : Fin r) : ℝ :=
  ∑ k, Dtilde m k *
    symplecticForm L (nodeSlice z m) (nodeSlice (kronSpaceMat d Dtilde *ᵥ zt) m)

theorem preprintElementEnergyFlux_def {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    preprintElementEnergyFlux L Dtilde = fun z zt m ↦
      ∑ k, Dtilde m k *
        symplecticForm L (nodeSlice z m) (nodeSlice (kronSpaceMat d Dtilde *ᵥ zt) m) :=
  rfl

@[simp]
theorem preprintElementEnergyFlux_apply {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (z zt : Fin d × Fin r → ℝ) (m : Fin r) :
    preprintElementEnergyFlux L Dtilde z zt m =
      ∑ k, Dtilde m k *
        symplecticForm L (nodeSlice z m) (nodeSlice (kronSpaceMat d Dtilde *ᵥ zt) m) :=
  rfl

private lemma symplecticForm_nodeSlice_kronSpaceMat {d r : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (u w : Fin d × Fin r → ℝ) (m : Fin r) :
    symplecticForm L (nodeSlice u m) (nodeSlice (kronSpaceMat d Dtilde *ᵥ w) m) =
      ∑ k, Dtilde m k * symplecticForm L (nodeSlice u m) (nodeSlice w k) := by
  have hnode : ∀ j, nodeSlice (kronSpaceMat d Dtilde *ᵥ w) m j =
      ∑ k, Dtilde m k * nodeSlice w k j := by
    intro j
    rw [kronSpaceMat_mulVec_nodeSlice, mulVec, dotProduct]
    rfl
  simp only [symplecticForm_apply, mulVec, dotProduct, hnode, nodeSlice_apply, Finset.mul_sum]
  calc (∑ i : Fin d, ∑ x : Fin d, ∑ k : Fin r,
          u (i, m) * (L i x * (Dtilde m k * w (x, k))))
    _ = ∑ i : Fin d, ∑ k : Fin r, ∑ x : Fin d,
          u (i, m) * (L i x * (Dtilde m k * w (x, k))) :=
        Finset.sum_congr rfl fun i _ ↦
          Finset.sum_comm (f := fun x k ↦ u (i, m) * (L i x * (Dtilde m k * w (x, k))))
    _ = ∑ k : Fin r, ∑ i : Fin d, ∑ x : Fin d,
          u (i, m) * (L i x * (Dtilde m k * w (x, k))) :=
        Finset.sum_comm
          (f := fun i k ↦ ∑ x : Fin d, u (i, m) * (L i x * (Dtilde m k * w (x, k))))
    _ = ∑ k : Fin r, ∑ i : Fin d, ∑ x : Fin d,
          Dtilde m k * (u (i, m) * (L i x * w (x, k))) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun x _ ↦ by ring

/-- **Theorem 2 (`rom.tex`)**:
for skew-symmetric `K` and any elementwise semi-discrete solution `z` of
`K z̃̇_m + L (D̃ₓ z̃)_m = ∇ S(z̃_m)`, the elementwise energy `E_m` and flux `F_m` satisfy
`d/dt E_m(t) = -F_m(t)`. -/
theorem semiDiscrete_local_energy_conservation_law {d r : ℕ}
    {K L : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewSymm K)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    {S : (Fin d → ℝ) → ℝ} {gradS : (Fin d → ℝ) → Fin d → ℝ}
    {z zt : ℝ → Fin d × Fin r → ℝ} {t : ℝ} (m : Fin r)
    (hzt : ∀ p, HasDerivAt (fun s ↦ z s p) (zt t p) t)
    (helem : K *ᵥ nodeSlice (zt t) m +
      L *ᵥ nodeSlice (kronSpaceMat d Dtilde *ᵥ z t) m = gradS (nodeSlice (z t) m))
    (hS : HasDerivAt (fun s ↦ S (nodeSlice (z s) m))
      (∑ i, nodeSlice (zt t) m i * gradS (nodeSlice (z t) m) i) t) :
    HasDerivAt (fun s ↦ reducedElementEnergy S L Dtilde (z s) m)
      (-reducedElementEnergyFlux L Dtilde (z t) (zt t) m) t := by
  have hnode : ∀ i, HasDerivAt (fun s ↦ nodeSlice (z s) m i) (nodeSlice (zt t) m i) t :=
    fun i ↦ hzt (i, m)
  have hdx : ∀ i, HasDerivAt (fun s ↦ nodeSlice (kronSpaceMat d Dtilde *ᵥ z s) m i)
      (nodeSlice (kronSpaceMat d Dtilde *ᵥ zt t) m i) t := by
    intro i
    simp only [nodeSlice_apply, mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun q _ ↦ (hzt q).const_mul (kronSpaceMat d Dtilde (i, m) q)
  have hquad := (hasDerivAt_symplecticForm L hnode hdx).const_mul (1 / 2 : ℝ)
  have hdiff := hS.sub hquad
  have hgrad : ∑ i, nodeSlice (zt t) m i * gradS (nodeSlice (z t) m) i =
      symplecticForm K (nodeSlice (zt t) m) (nodeSlice (zt t) m) +
        symplecticForm L (nodeSlice (zt t) m)
          (nodeSlice (kronSpaceMat d Dtilde *ᵥ z t) m) := by
    have hv := congrArg (fun w ↦ ∑ i, nodeSlice (zt t) m i * w i) helem.symm
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib] using hv
  have hKzero : symplecticForm K (nodeSlice (zt t) m) (nodeSlice (zt t) m) = 0 :=
    symplecticForm_self_eq_zero_of_isSkewSymm hK _
  have hflux1 := symplecticForm_nodeSlice_kronSpaceMat L Dtilde (zt t) (z t) m
  have hflux2 := symplecticForm_nodeSlice_kronSpaceMat L Dtilde (z t) (zt t) m
  have hderiv_val :
      ∑ i, nodeSlice (zt t) m i * gradS (nodeSlice (z t) m) i -
        (1 / 2 : ℝ) *
          (symplecticForm L (nodeSlice (zt t) m) (nodeSlice (kronSpaceMat d Dtilde *ᵥ z t) m) +
            symplecticForm L (nodeSlice (z t) m)
              (nodeSlice (kronSpaceMat d Dtilde *ᵥ zt t) m)) =
      -reducedElementEnergyFlux L Dtilde (z t) (zt t) m := by
    rw [hgrad, hKzero, zero_add, hflux1, hflux2, reducedElementEnergyFlux_apply]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [← hderiv_val]
  exact hdiff

/-- Skew-symmetry of `L` and `D̃ₓ` implies the elementwise energy fluxes telescope to zero:
`∑_m F_m = 0`. -/
theorem semiDiscrete_local_energy_flux_sum_zero {d r : ℕ}
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : IsSkewSymm L)
    {Dtilde : Matrix (Fin r) (Fin r) ℝ} (hD : IsSkewSymm Dtilde)
    (z zt : Fin d × Fin r → ℝ) :
    ∑ m, reducedElementEnergyFlux L Dtilde z zt m = 0 := by
  simp only [reducedElementEnergyFlux_apply, ← Finset.mul_sum]
  suffices hsum : ∑ m, ∑ k, Dtilde m k *
      (symplecticForm L (nodeSlice z m) (nodeSlice zt k) -
        symplecticForm L (nodeSlice zt m) (nodeSlice z k)) = 0 by
    rw [hsum, mul_zero]
  have hswap : ∑ m, ∑ k, Dtilde m k *
      (symplecticForm L (nodeSlice z m) (nodeSlice zt k) -
        symplecticForm L (nodeSlice zt m) (nodeSlice z k)) =
      ∑ m, ∑ k, -(Dtilde m k *
        (symplecticForm L (nodeSlice z m) (nodeSlice zt k) -
          symplecticForm L (nodeSlice zt m) (nodeSlice z k))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hDT : Dtilde k m = -Dtilde m k := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
        congrFun (congrFun ((isSkewSymm_iff Dtilde).mp hD) m) k
    have hL1 : symplecticForm L (nodeSlice z k) (nodeSlice zt m) =
        -symplecticForm L (nodeSlice zt m) (nodeSlice z k) :=
      symplecticForm_neg_of_isSkewSymm hL _ _
    have hL2 : symplecticForm L (nodeSlice zt k) (nodeSlice z m) =
        -symplecticForm L (nodeSlice z m) (nodeSlice zt k) :=
      symplecticForm_neg_of_isSkewSymm hL _ _
    rw [hDT, hL1, hL2]
    ring
  simp only [Finset.sum_neg_distrib] at hswap
  linarith

/-- **Global ROM energy conservation**: along any trajectory of the Galerkin-projected ROM
`K_r z̃̇ + L_r D̃ₓ z̃ = Vᵀ ∇ S(V z̃)` with skew-symmetric `K, L, D̃ₓ`, the global reduced energy
`S(V z̃) - (1 / 2) z̃ᵀ (L_r D̃ₓ) z̃` has zero time derivative. -/
theorem semiDiscrete_rom_global_energy_conserved {d N r : ℕ}
    {K L : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewSymm K) (hL : IsSkewSymm L)
    {Dtilde : Matrix (Fin r) (Fin r) ℝ} (hD : IsSkewSymm Dtilde)
    (V : Matrix (Fin N) (Fin r) ℝ)
    {SFull : (Fin d × Fin N → ℝ) → ℝ} {gradSFull : (Fin d × Fin N → ℝ) → Fin d × Fin N → ℝ}
    {z zt : ℝ → Fin d × Fin r → ℝ} {t : ℝ}
    (hzt : ∀ p, HasDerivAt (fun s ↦ z s p) (zt t p) t)
    (hrom : kronStateMat K r *ᵥ zt t +
      kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ z t) =
      (kronBasis d V)ᵀ *ᵥ gradSFull (kronBasis d V *ᵥ z t))
    (hS : HasDerivAt (fun s ↦ SFull (kronBasis d V *ᵥ z s))
      (∑ q, (kronBasis d V *ᵥ zt t) q * gradSFull (kronBasis d V *ᵥ z t) q) t) :
    HasDerivAt (fun s ↦ SFull (kronBasis d V *ᵥ z s) -
      (1 / 2 : ℝ) * symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (z s) (z s)) 0 t := by
  have hadj : ∑ q, (kronBasis d V *ᵥ zt t) q * gradSFull (kronBasis d V *ᵥ z t) q =
      ∑ p, zt t p * ((kronBasis d V)ᵀ *ᵥ gradSFull (kronBasis d V *ᵥ z t)) p := by
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hgrad : ∑ p, zt t p * ((kronBasis d V)ᵀ *ᵥ gradSFull (kronBasis d V *ᵥ z t)) p =
      symplecticForm (kronStateMat K r) (zt t) (zt t) +
        symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (zt t) (z t) := by
    have hv := congrArg (fun w ↦ ∑ p, zt t p * w p) hrom.symm
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Matrix.mulVec_mulVec] using hv
  have hKzero : symplecticForm (kronStateMat K r) (zt t) (zt t) = 0 :=
    symplecticForm_self_eq_zero_of_isSkewSymm (kronStateMat_isSkewSymm hK r) _
  have hquad := hasDerivAt_symplecticForm_self_of_isSymm (mul_kronSpaceMat_isSymm hL hD) hzt
  have hdiff := hS.sub hquad
  convert hdiff using 1
  rw [hadj, hgrad, hKzero, zero_add, sub_self]

/-- **Counterexample to the un-repaired preprint flux formula (`rom.tex`, line 80)**:
for `d = 2, r = 2` with `K = !![0, -1; 1, 0]`, `L = !![0, 1; -1, 0]`, `D̃ₓ = !![0, 1; -1, 0]`,
`S(w) = (1 / 2) (w 0)²`, and linear trajectory `z(t) = z₀ + t • z₁` solving the elementwise
semi-discrete equation at `t = 0`, at node `m = 1` we have `E₁'(0) = -1` and
`F₁^{\mathrm{lit}}(0) = -1`, so `E₁'(0) + F₁^{\mathrm{lit}}(0) = -2 ≠ 0` (whereas
`E₁'(0) + reducedElementEnergyFlux L D̃ₓ (z 0) (z₁) 1 = -1 + 1 = 0`). -/
theorem preprint_local_energy_flux_counterexample :
    ∃ (K L Dtilde : Matrix (Fin 2) (Fin 2) ℝ) (S : (Fin 2 → ℝ) → ℝ)
      (gradS : (Fin 2 → ℝ) → Fin 2 → ℝ) (z zt : ℝ → Fin 2 × Fin 2 → ℝ) (m : Fin 2),
      IsSkewSymm K ∧ IsSkewSymm L ∧ IsSkewSymm Dtilde ∧
      (∀ p, HasDerivAt (fun s ↦ z s p) (zt 0 p) 0) ∧
      (∀ n, K *ᵥ nodeSlice (zt 0) n +
        L *ᵥ nodeSlice (kronSpaceMat 2 Dtilde *ᵥ z 0) n = gradS (nodeSlice (z 0) n)) ∧
      (∀ n, HasDerivAt (fun s ↦ S (nodeSlice (z s) n))
        (∑ i, nodeSlice (zt 0) n i * gradS (nodeSlice (z 0) n) i) 0) ∧
      ∃ Et : ℝ,
        HasDerivAt (fun s ↦ reducedElementEnergy S L Dtilde (z s) m) Et 0 ∧
        Et + reducedElementEnergyFlux L Dtilde (z 0) (zt 0) m = 0 ∧
        Et + preprintElementEnergyFlux L Dtilde (z 0) (zt 0) m ≠ 0 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let Dtilde : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let S : (Fin 2 → ℝ) → ℝ := fun w ↦ (1 / 2 : ℝ) * (w 0) ^ 2
  let gradS : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w ↦ ![w 0, 0]
  let z0 : Fin 2 × Fin 2 → ℝ := fun p ↦
    match p with
    | (0, 0) => 1
    | (1, 0) => 2
    | (0, 1) => 1
    | (1, 1) => 0
  let z1 : Fin 2 × Fin 2 → ℝ := fun p ↦
    match p with
    | (0, 0) => 1
    | (1, 0) => -1
    | (0, 1) => -1
    | (1, 1) => -3
  let z : ℝ → Fin 2 × Fin 2 → ℝ := fun s p ↦ z0 p + s * z1 p
  let zt : ℝ → Fin 2 × Fin 2 → ℝ := fun _ p ↦ z1 p
  have hK : IsSkewSymm K := by
    rw [isSkewSymm_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  have hL : IsSkewSymm L := by
    rw [isSkewSymm_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L]
  have hD : IsSkewSymm Dtilde := by
    rw [isSkewSymm_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Dtilde]
  have hz_eq : z 0 = z0 := by
    ext p
    simp [z]
  have hzt_eq : zt 0 = z1 := rfl
  have hderiv : ∀ p, HasDerivAt (fun s ↦ z s p) (zt 0 p) 0 := fun p ↦ by
    simpa [z, hzt_eq] using ((hasDerivAt_id (0 : ℝ)).mul_const (z1 p)).const_add (z0 p)
  have helem : ∀ n, K *ᵥ nodeSlice (zt 0) n +
      L *ᵥ nodeSlice (kronSpaceMat 2 Dtilde *ᵥ z 0) n = gradS (nodeSlice (z 0) n) := by
    intro n
    rw [hz_eq, hzt_eq]
    ext i
    fin_cases n <;> fin_cases i <;>
      simp [K, L, Dtilde, gradS, z0, z1, mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply];
      norm_num
  have hS : ∀ n, HasDerivAt (fun s ↦ S (nodeSlice (z s) n))
      (∑ i, nodeSlice (zt 0) n i * gradS (nodeSlice (z 0) n) i) 0 := by
    intro n
    have h0 : HasDerivAt (fun s ↦ z s (0, n)) (z1 (0, n)) 0 := by
      simpa [z] using ((hasDerivAt_id (0 : ℝ)).mul_const (z1 (0, n))).const_add (z0 (0, n))
    have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (z s (0, n) * z s (0, n)))
        ((1 / 2 : ℝ) * (z1 (0, n) * z 0 (0, n) + z 0 (0, n) * z1 (0, n))) 0 :=
      (h0.mul h0).const_mul (1 / 2 : ℝ)
    simp only [S, nodeSlice_apply, sq]
    convert hsq using 1
    fin_cases n <;>
      simp [hz_eq, hzt_eq, gradS, z0, z1, Fin.sum_univ_two] <;>
      ring
  refine ⟨K, L, Dtilde, S, gradS, z, zt, 1, hK, hL, hD, hderiv, helem, hS,
    -reducedElementEnergyFlux L Dtilde (z 0) (zt 0) 1, ?_, by ring, ?_⟩
  · exact semiDiscrete_local_energy_conservation_law hK Dtilde 1 hderiv (helem 1) (hS 1)
  · rw [hz_eq, hzt_eq]
    simp only [reducedElementEnergyFlux_apply, preprintElementEnergyFlux_apply,
      symplecticForm_apply, mulVec, dotProduct, nodeSlice_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, L, Dtilde, z0, z1]
    norm_num

end SemiDiscreteEnergyConservation

section ImplicitMidpointAndOpInf

/-- **Fully-discrete symplectic conservation (`rom.tex`)**:
under the implicit midpoint discretization `δₜ K_r ξⁿ + L_r D̃ₓ μₜ ξⁿ = Hⁿ μₜ ξⁿ` with
skew-symmetric `K, L, D̃ₓ` and symmetric `Hⁿ`, the discrete symplectic form `ωⁿ = (ξⁿ)ᵀ K_r ηⁿ`
satisfies `δₜ ωⁿ = 0`. -/
theorem implicitMidpoint_discrete_symplectic_conservation {d r : ℕ}
    {K L : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewSymm K) (hL : IsSkewSymm L)
    {Dtilde : Matrix (Fin r) (Fin r) ℝ} (hD : IsSkewSymm Dtilde)
    (dt : ℝ) {H : ℕ → Matrix (Fin d × Fin r) (Fin d × Fin r) ℝ} (hH : ∀ n, (H n).IsSymm)
    {ξ η : ℕ → Fin d × Fin r → ℝ}
    (hvarξ : ∀ n, kronStateMat K r *ᵥ seqDeltaT dt ξ n +
      kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ seqMuT ξ n) = H n *ᵥ seqMuT ξ n)
    (hvarη : ∀ n, kronStateMat K r *ᵥ seqDeltaT dt η n +
      kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ seqMuT η n) = H n *ᵥ seqMuT η n)
    (n : ℕ) :
    seqDeltaT dt (fun k (_ : Unit) ↦ symplecticForm (kronStateMat K r) (ξ k) (η k)) n () = 0 := by
  have hprod :
      seqDeltaT dt (fun k (_ : Unit) ↦ symplecticForm (kronStateMat K r) (ξ k) (η k)) n () =
        symplecticForm (kronStateMat K r) (seqMuT ξ n) (seqDeltaT dt η n) +
          symplecticForm (kronStateMat K r) (seqDeltaT dt ξ n) (seqMuT η n) := by
    simp only [seqDeltaT_apply, seqMuT_apply, symplecticForm_apply, mulVec, dotProduct,
      ← Finset.sum_sub_distrib, div_eq_mul_inv]
    have hdiv :
        (∑ p : Fin d × Fin r,
          (ξ (n + 1) p * ∑ q, kronStateMat K r p q * η (n + 1) q -
            ξ n p * ∑ q, kronStateMat K r p q * η n q)) * dt⁻¹ =
        ∑ p : Fin d × Fin r,
          (ξ (n + 1) p * ∑ q, kronStateMat K r p q * η (n + 1) q -
            ξ n p * ∑ q, kronStateMat K r p q * η n q) * dt⁻¹ :=
      Finset.sum_mul Finset.univ _ _
    rw [hdiv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finset.mul_sum, sub_mul]
    rw [Finset.sum_mul Finset.univ _ _, Finset.sum_mul Finset.univ _ _]
    exact (Finset.sum_sub_distrib _ _).symm.trans
      ((Finset.sum_congr rfl fun q _ ↦ by ring).trans Finset.sum_add_distrib)
  have hKr : IsSkewSymm (kronStateMat K r) := kronStateMat_isSkewSymm hK r
  have hskew : symplecticForm (kronStateMat K r) (seqDeltaT dt ξ n) (seqMuT η n) =
      -symplecticForm (kronStateMat K r) (seqMuT η n) (seqDeltaT dt ξ n) :=
    symplecticForm_neg_of_isSkewSymm hKr _ _
  have hpairξ : symplecticForm (kronStateMat K r) (seqMuT η n) (seqDeltaT dt ξ n) +
      symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (seqMuT η n) (seqMuT ξ n) =
      symplecticForm (H n) (seqMuT η n) (seqMuT ξ n) := by
    have hv := congrArg (fun w ↦ ∑ p, seqMuT η n p * w p) (hvarξ n)
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Matrix.mulVec_mulVec] using hv
  have hpairη : symplecticForm (kronStateMat K r) (seqMuT ξ n) (seqDeltaT dt η n) +
      symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (seqMuT ξ n) (seqMuT η n) =
      symplecticForm (H n) (seqMuT ξ n) (seqMuT η n) := by
    have hv := congrArg (fun w ↦ ∑ p, seqMuT ξ n p * w p) (hvarη n)
    simpa only [symplecticForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Matrix.mulVec_mulVec] using hv
  have hsymA :
      symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (seqMuT ξ n) (seqMuT η n) =
      symplecticForm (kronStateMat L r * kronSpaceMat d Dtilde) (seqMuT η n) (seqMuT ξ n) :=
    symplecticForm_eq_of_isSymm (mul_kronSpaceMat_isSymm hL hD) _ _
  have hsymH : symplecticForm (H n) (seqMuT ξ n) (seqMuT η n) =
      symplecticForm (H n) (seqMuT η n) (seqMuT ξ n) :=
    symplecticForm_eq_of_isSymm (hH n) _ _
  linarith

/-- Stepwise preservation `(ξ^{n+1})ᵀ K_r η^{n+1} = (ξⁿ)ᵀ K_r ηⁿ` when `Δt ≠ 0`. -/
theorem implicitMidpoint_symplecticForm_eq {d r : ℕ}
    {K L : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewSymm K) (hL : IsSkewSymm L)
    {Dtilde : Matrix (Fin r) (Fin r) ℝ} (hD : IsSkewSymm Dtilde)
    {dt : ℝ} (hdt : dt ≠ 0)
    {H : ℕ → Matrix (Fin d × Fin r) (Fin d × Fin r) ℝ} (hH : ∀ n, (H n).IsSymm)
    {ξ η : ℕ → Fin d × Fin r → ℝ}
    (hvarξ : ∀ n, kronStateMat K r *ᵥ seqDeltaT dt ξ n +
      kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ seqMuT ξ n) = H n *ᵥ seqMuT ξ n)
    (hvarη : ∀ n, kronStateMat K r *ᵥ seqDeltaT dt η n +
      kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ seqMuT η n) = H n *ᵥ seqMuT η n)
    (n : ℕ) :
    symplecticForm (kronStateMat K r) (ξ (n + 1)) (η (n + 1)) =
      symplecticForm (kronStateMat K r) (ξ n) (η n) := by
  have h0 := implicitMidpoint_discrete_symplectic_conservation hK hL hD dt hH hvarξ hvarη n
  rw [seqDeltaT_apply, div_eq_zero_iff] at h0
  rcases h0 with hsub | hdt0
  · exact sub_eq_zero.mp hsub
  · exact absurd hdt0 hdt

/-- **Multi-symplectic OpInf remark (`rom.tex`, lines 136–138)**:
for any skew-symmetric inferred matrix `D̃ₓ`, the Kronecker-lifted operator `I_d ⊗ₖ D̃ₓ` is
skew-symmetric, `L_r (I_d ⊗ₖ D̃ₓ)` is symmetric, and the resulting implicit midpoint ROM is
multi-symplectic. -/
theorem opInf_learned_rom_is_multisymplectic {d r : ℕ}
    {K L : Matrix (Fin d) (Fin d) ℝ} (hK : IsSkewSymm K) (hL : IsSkewSymm L)
    {Dtilde : Matrix (Fin r) (Fin r) ℝ} (hD : IsSkewSymm Dtilde) :
    IsSkewSymm (kronSpaceMat d Dtilde) ∧
      (kronStateMat L r * kronSpaceMat d Dtilde).IsSymm ∧
      ∀ (dt : ℝ) (H : ℕ → Matrix (Fin d × Fin r) (Fin d × Fin r) ℝ)
        (ξ η : ℕ → Fin d × Fin r → ℝ),
        (∀ n, (H n).IsSymm) →
        (∀ n, kronStateMat K r *ᵥ seqDeltaT dt ξ n +
          kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ seqMuT ξ n) = H n *ᵥ seqMuT ξ n) →
        (∀ n, kronStateMat K r *ᵥ seqDeltaT dt η n +
          kronStateMat L r *ᵥ (kronSpaceMat d Dtilde *ᵥ seqMuT η n) = H n *ᵥ seqMuT η n) →
        ∀ n, seqDeltaT dt
          (fun k (_ : Unit) ↦ symplecticForm (kronStateMat K r) (ξ k) (η k)) n () = 0 :=
  ⟨kronSpaceMat_isSkewSymm d hD, mul_kronSpaceMat_isSymm hL hD,
    fun dt H ξ η hH hvarξ hvarη n ↦
      implicitMidpoint_discrete_symplectic_conservation hK hL hD dt (H := H) (ξ := ξ) (η := η)
        hH hvarξ hvarη n⟩

end ImplicitMidpointAndOpInf

end

end Papers.arxiv_2409_10432

end
