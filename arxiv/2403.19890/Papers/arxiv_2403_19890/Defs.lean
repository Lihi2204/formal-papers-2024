module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin D. Stubbs, Simon Becker, Lin Lin, "On
   the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems",
   arXiv:2403.19890 (v1), https://arxiv.org/abs/2403.19890. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.FermionicFock
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the Flat-Band Interacting (FBI) Hamiltonian

This module formalizes the momentum grid `KGrid`, extended momentum lattice `ℤ × ℤ`
(representing `K + Γ*`), periodic flat-band Bloch systems `FlatBandSystem`, the grid connectivity
assumption `GridAssumption`, form factor matrices `formFactor`, Lemma A.1
(`lem:form-factor-identities`), expanded momentum-shift and block form factor matrices, the
many-body density operators `densityOp` (including `adjoint (densityOp S q') = densityOp S (-q')`),
and the flat-band interacting Hamiltonian `fbiHamiltonian`.

## Main declarations

- `Papers.arxiv_2403_19890.KGrid`, `Papers.arxiv_2403_19890.ModeIndex`: discretized Brillouin
  zone grid `K` and single-particle band-momentum index type.
- `Papers.arxiv_2403_19890.FlatBandSystem`: periodic Bloch eigenfunctions on a complex Hilbert
  space with unitary reciprocal-lattice shifts.
- `Papers.arxiv_2403_19890.GridAssumption`: Assumption 1 (`assume:grid`).
- `Papers.arxiv_2403_19890.FlatBandSystem.formFactor`,
  `Papers.arxiv_2403_19890.FlatBandSystem.formFactor_conjTranspose`,
  `Papers.arxiv_2403_19890.FlatBandSystem.formFactor_shift`: form factor matrix and Lemma A.1
  (`lem:form-factor-identities`).
- `Papers.arxiv_2403_19890.densityOp`, `Papers.arxiv_2403_19890.adjoint_densityOp`:
  many-body density operator and its adjoint symmetry.
- `Papers.arxiv_2403_19890.CoulombPotential`, `Papers.arxiv_2403_19890.fbiHamiltonian`,
  `Papers.arxiv_2403_19890.IsManyBodyGroundState`,
  `Papers.arxiv_2403_19890.IsHFGroundState`: the frustration-free FBI Hamiltonian and its
  many-body and Hartree-Fock ground states.

## Source correspondence

Formalizes Section 2 (`sec:flat-band-inter`, eqs. `eq:mcK`, `assume:grid`, `eq:car-definition`,
`eq:form-factor-def`, `eq:h-fbi`), Section 3 (`eq:1rdm-matrix`, `eq:q-def`, momentum shift and
block form factor matrices), and Appendix A (`lem:form-factor-identities`, `eq:form-factor-dagger`,
`eq:form-factor-shift`) of `arXiv:2403.19890v1`.

## Formalization Notes

None in the definitions and Lemma A.1 formalized in this module.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators Matrix.Norms.Frobenius
open QuantumInformation

namespace Papers.arxiv_2403_19890

section MomentumGrid

/-- Discretized moiré Brillouin zone grid `K ≅ (ℤ / nkx ℤ) × (ℤ / nky ℤ)`. -/
abbrev KGrid (nkx nky : ℕ) : Type := ZMod nkx × ZMod nky

/-- Quotient projection `K + Γ* → K` sending an extended momentum `(a, b) ∈ ℤ × ℤ` to its
Brillouin zone representative modulo `(nkx, nky)`. -/
def toKGrid (nkx nky : ℕ) : (ℤ × ℤ) →+ KGrid nkx nky where
  toFun p := ((p.1 : ZMod nkx), (p.2 : ZMod nky))
  map_zero' := by simp
  map_add' p q := by simp

lemma toKGrid_apply (nkx nky : ℕ) (p : ℤ × ℤ) :
    toKGrid nkx nky p = ((p.1 : ZMod nkx), (p.2 : ZMod nky)) := by rfl

/-- Canonical representative `K → K + Γ*` with coordinates in
`{0, …, nkx - 1} × {0, …, nky - 1}`. -/
def liftKGrid (nkx nky : ℕ) (k : KGrid nkx nky) : ℤ × ℤ :=
  ((k.1.val : ℤ), (k.2.val : ℤ))

lemma liftKGrid_def (nkx nky : ℕ) (k : KGrid nkx nky) :
    liftKGrid nkx nky k = ((k.1.val : ℤ), (k.2.val : ℤ)) := by rfl

@[simp]
lemma toKGrid_liftKGrid (nkx nky : ℕ) [NeZero nkx] [NeZero nky] (k : KGrid nkx nky) :
    toKGrid nkx nky (liftKGrid nkx nky k) = k := by
  ext <;> simp [toKGrid_apply, liftKGrid_def]

/-- Embedding of reciprocal lattice vectors `Γ* ≅ ℤ × ℤ` into the extended momentum lattice
`K + Γ* ≅ ℤ × ℤ` via `(m₁, m₂) ↦ (m₁ * nkx, m₂ * nky)`. -/
def recipLift (nkx nky : ℕ) : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun G := (G.1 * (nkx : ℤ), G.2 * (nky : ℤ))
  map_zero' := by simp
  map_add' G₁ G₂ := by
    ext <;> simp [add_mul]

lemma recipLift_apply (nkx nky : ℕ) (G : ℤ × ℤ) :
    recipLift nkx nky G = (G.1 * (nkx : ℤ), G.2 * (nky : ℤ)) := by rfl

@[simp]
lemma toKGrid_recipLift (nkx nky : ℕ) (G : ℤ × ℤ) :
    toKGrid nkx nky (recipLift nkx nky G) = 0 := by
  ext <;> simp [toKGrid_apply, recipLift_apply]

/-- Predicate testing membership `q' ∈ Γ*` inside the extended momentum lattice `K + Γ*`. -/
def isRecip (nkx nky : ℕ) (q' : ℤ × ℤ) : Prop :=
  toKGrid nkx nky q' = 0

lemma isRecip_iff (nkx nky : ℕ) (q' : ℤ × ℤ) :
    isRecip nkx nky q' ↔ toKGrid nkx nky q' = 0 := by rfl

instance instDecidablePredIsRecip (nkx nky : ℕ) :
    DecidablePred (isRecip nkx nky) := fun q' ↦
  inferInstanceAs (Decidable (toKGrid nkx nky q' = 0))

lemma isRecip_iff_exists_recipLift (nkx nky : ℕ) (q' : ℤ × ℤ) :
    isRecip nkx nky q' ↔ ∃ G : ℤ × ℤ, q' = recipLift nkx nky G := by
  constructor
  · intro h
    have h1 : (q'.1 : ZMod nkx) = 0 := congrArg Prod.fst h
    have h2 : (q'.2 : ZMod nky) = 0 := congrArg Prod.snd h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    rcases h1 with ⟨m₁, hm₁⟩
    rcases h2 with ⟨m₂, hm₂⟩
    refine ⟨(m₁, m₂), ?_⟩
    ext <;> simp [recipLift_apply, hm₁, hm₂, mul_comm]
  · rintro ⟨G, rfl⟩
    exact toKGrid_recipLift nkx nky G

lemma exists_recipLift_sub_liftKGrid (nkx nky : ℕ) [NeZero nkx] [NeZero nky] (p : ℤ × ℤ) :
    ∃ G : ℤ × ℤ, p = liftKGrid nkx nky (toKGrid nkx nky p) + recipLift nkx nky G := by
  have h0 : isRecip nkx nky (p - liftKGrid nkx nky (toKGrid nkx nky p)) := by
    rw [isRecip_iff, map_sub, toKGrid_liftKGrid, sub_self]
  rcases (isRecip_iff_exists_recipLift nkx nky _).mp h0 with ⟨G, hG⟩
  exact ⟨G, eq_add_of_sub_eq' hG⟩

/-- Single-particle mode index `(n, k) ∈ N × K` where `N = Fin (2 * M)` indexes the `2M` flat
bands and `k ∈ K` indexes the discretized moiré Brillouin zone grid. -/
@[ext]
structure ModeIndex (M nkx nky : ℕ) where
  /-- Flat-band index `n ∈ {0, …, 2M - 1}`. -/
  band : Fin (2 * M)
  /-- Momentum grid index `k ∈ K`. -/
  mom : KGrid nkx nky

section ModeIndexInstances

variable {M nkx nky : ℕ} [NeZero nkx] [NeZero nky]

instance instDecidableEqModeIndex : DecidableEq (ModeIndex M nkx nky) := fun a b ↦
  decidable_of_iff (a.band = b.band ∧ a.mom = b.mom)
    ⟨fun ⟨h1, h2⟩ ↦ ModeIndex.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Canonical encoding of `ModeIndex M nkx nky` into `Fin (2 * M) × ZMod nkx × ZMod nky`. -/
def modeIndexEquiv : ModeIndex M nkx nky ≃ Fin (2 * M) × KGrid nkx nky where
  toFun m := (m.band, m.mom)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [NeZero nkx] [NeZero nky] in
@[simp]
lemma modeIndexEquiv_apply (m : ModeIndex M nkx nky) :
    modeIndexEquiv m = (m.band, m.mom) := by rfl

omit [NeZero nkx] [NeZero nky] in
@[simp]
lemma modeIndexEquiv_symm_apply (p : Fin (2 * M) × KGrid nkx nky) :
    modeIndexEquiv.symm p = ⟨p.1, p.2⟩ := by rfl

instance instFintypeModeIndex : Fintype (ModeIndex M nkx nky) :=
  Fintype.ofEquiv (Fin (2 * M) × KGrid nkx nky) modeIndexEquiv.symm

lemma card_modeIndex : Fintype.card (ModeIndex M nkx nky) = 2 * M * nkx * nky := by
  rw [Fintype.card_congr modeIndexEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, ZMod.card, ZMod.card]
  ring

/-- Lexicographic key embedding `ModeIndex M nkx nky` into `Lex (Fin (2 * M) × Lex (ℕ × ℕ))`. -/
def modeIndexLexKey (m : ModeIndex M nkx nky) :
    Lex (Fin (2 * M) × Lex (ℕ × ℕ)) :=
  toLex (m.band, toLex (m.mom.1.val, m.mom.2.val))

lemma modeIndexLexKey_injective :
    Function.Injective (modeIndexLexKey (M := M) (nkx := nkx) (nky := nky)) := by
  intro a b h
  have h1 : a.band = b.band := congrArg (fun x ↦ (ofLex x).1) h
  have h2 : a.mom.1.val = b.mom.1.val := congrArg (fun x ↦ (ofLex (ofLex x).2).1) h
  have h3 : a.mom.2.val = b.mom.2.val := congrArg (fun x ↦ (ofLex (ofLex x).2).2) h
  refine ModeIndex.ext h1 ?_
  ext
  · exact ZMod.val_injective nkx h2
  · exact ZMod.val_injective nky h3

instance instLinearOrderModeIndex : LinearOrder (ModeIndex M nkx nky) :=
  LinearOrder.lift' modeIndexLexKey modeIndexLexKey_injective

end ModeIndexInstances

end MomentumGrid

section FlatBandSystemSection

universe u

/-- A periodic flat-band Bloch system on a complex Hilbert space `ℋ` with `2M` flat bands over the
momentum grid `KGrid nkx nky` and unitary reciprocal-lattice shift representation `shift`. -/
structure FlatBandSystem (M nkx nky : ℕ)
    (ℋ : Type u) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] where
  /-- Unitary shift operator `T_G` corresponding to reciprocal lattice vector `G ∈ Γ*`. -/
  shift : (ℤ × ℤ) → (ℋ ≃ₗᵢ[ℂ] ℋ)
  /-- `T_0 = id`. -/
  shift_zero : shift 0 = LinearIsometryEquiv.refl ℂ ℋ
  /-- Homomorphism property `T_{G₁ + G₂} = T_{G₁} ∘ T_{G₂}`. -/
  shift_add : ∀ G₁ G₂ : ℤ × ℤ, shift (G₁ + G₂) = (shift G₂).trans (shift G₁)
  /-- Periodic Bloch eigenfunctions `u_{n, p}` for `n ∈ Fin (2 * M)` and `p ∈ K + Γ*`. -/
  bloch : Fin (2 * M) → (ℤ × ℤ) → ℋ
  /-- Orthonormality of the flat-band Bloch functions at each momentum `p ∈ K + Γ*`. -/
  bloch_orthonormal : ∀ p : ℤ × ℤ, Orthonormal ℂ (fun n ↦ bloch n p)
  /-- Periodic Bloch gauge condition `u_{n, p + G} = T_G u_{n, p}` for all `G ∈ Γ*`. -/
  bloch_gauge : ∀ (n : Fin (2 * M)) (p G : ℤ × ℤ),
    bloch n (p + recipLift nkx nky G) = shift G (bloch n p)

namespace FlatBandSystem

variable {M nkx nky : ℕ}
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable (S : FlatBandSystem M nkx nky ℋ)

/-- The flat-band subspace `V(k) = span { u_{n, k} : n ∈ N }` at momentum `k ∈ K`. -/
noncomputable def flatBandSubspace (k : KGrid nkx nky) : Submodule ℂ ℋ :=
  Submodule.span ℂ (Set.range fun n : Fin (2 * M) ↦ S.bloch n (liftKGrid nkx nky k))

lemma flatBandSubspace_def (k : KGrid nkx nky) :
    S.flatBandSubspace k =
      Submodule.span ℂ (Set.range fun n : Fin (2 * M) ↦ S.bloch n (liftKGrid nkx nky k)) := by
  rfl

instance instFiniteDimensionalFlatBandSubspace (k : KGrid nkx nky) :
    FiniteDimensional ℂ (S.flatBandSubspace k) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

instance instCompleteSpaceFlatBandSubspace (k : KGrid nkx nky) :
    CompleteSpace (S.flatBandSubspace k) :=
  FiniteDimensional.completeSpace ℂ (S.flatBandSubspace k)

instance instHasOrthogonalProjectionFlatBandSubspace (k : KGrid nkx nky) :
    (S.flatBandSubspace k).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (S.flatBandSubspace k)

/-- The orthogonal projector `Π(k)` onto the flat-band subspace at momentum `k ∈ K`. -/
noncomputable def flatBandProj (k : KGrid nkx nky) : ℋ →L[ℂ] ℋ :=
  (S.flatBandSubspace k).starProjection

lemma flatBandProj_def (k : KGrid nkx nky) :
    S.flatBandProj k = (S.flatBandSubspace k).starProjection := by rfl

/-- Grid connectivity assumption: every pair of momenta `k, k' ∈ K` is joined by a finite path
in `K` whose consecutive flat-band projections satisfy `‖Π(k_{i+1}) - Π(k_i)‖ < 1`. -/
def GridAssumption : Prop :=
  ∀ k k' : KGrid nkx nky, ∃ (L : ℕ) (path : Fin (L + 1) → KGrid nkx nky),
    path 0 = k ∧ path (Fin.last L) = k' ∧
      ∀ i : Fin L, ‖S.flatBandProj (path i.succ) - S.flatBandProj (path i.castSucc)‖ < 1

lemma gridAssumption_iff :
    S.GridAssumption ↔
      ∀ k k' : KGrid nkx nky, ∃ (L : ℕ) (path : Fin (L + 1) → KGrid nkx nky),
        path 0 = k ∧ path (Fin.last L) = k' ∧
          ∀ i : Fin L, ‖S.flatBandProj (path i.succ) - S.flatBandProj (path i.castSucc)‖ < 1 := by
  rfl

/-- The form factor matrix `[Λ_k(q')]_{mn} = ⟪u_{m, k}, u_{n, k + q'}⟫`. -/
noncomputable def formFactor (k q' : ℤ × ℤ) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ :=
  Matrix.of fun m n ↦ ⟪S.bloch m k, S.bloch n (k + q')⟫_ℂ

lemma formFactor_def (k q' : ℤ × ℤ) :
    S.formFactor k q' = Matrix.of fun m n ↦ ⟪S.bloch m k, S.bloch n (k + q')⟫_ℂ := by rfl

@[simp]
lemma formFactor_apply (k q' : ℤ × ℤ) (m n : Fin (2 * M)) :
    S.formFactor k q' m n = ⟪S.bloch m k, S.bloch n (k + q')⟫_ℂ := by rfl

/-- At `q' = 0`, the form factor matrix is the identity: `Λ_k(0) = I`. -/
@[simp]
theorem formFactor_zero (k : ℤ × ℤ) : S.formFactor k 0 = 1 := by
  ext m n
  rw [formFactor_apply, add_zero, Matrix.one_apply]
  by_cases h : m = n
  · subst h
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, (S.bloch_orthonormal k).1 m]
    simp
  · simp only [h, ↓reduceIte]
    exact (S.bloch_orthonormal k).2 h

/-- Conjugate transpose identity for form factors: `Λ_k(q')† = Λ_{k + q'}(-q')`. -/
theorem formFactor_conjTranspose (k q' : ℤ × ℤ) :
    (S.formFactor k q')ᴴ = S.formFactor (k + q') (-q') := by
  ext m n
  simp only [Matrix.conjTranspose_apply, formFactor_apply, RCLike.star_def,
    add_neg_cancel_right]
  exact inner_conj_symm (S.bloch m (k + q')) (S.bloch n k)

/-- Reciprocal-lattice shift invariance of form factors: `Λ_{k + G'}(q') = Λ_k(q')` for all
`G' ∈ Γ*`. -/
theorem formFactor_shift (k q' G' : ℤ × ℤ) :
    S.formFactor (k + recipLift nkx nky G') q' = S.formFactor k q' := by
  ext m n
  simp only [formFactor_apply]
  have hadd : k + recipLift nkx nky G' + q' = (k + q') + recipLift nkx nky G' := by abel
  rw [hadd, S.bloch_gauge m k G', S.bloch_gauge n (k + q') G',
    LinearIsometryEquiv.inner_map_map]

/-- Form factor indexed by a grid momentum `k ∈ K` and shift `q' ∈ K + Γ*`. -/
noncomputable def formFactorGrid (k : KGrid nkx nky) (q' : ℤ × ℤ) :
    Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ :=
  S.formFactor (liftKGrid nkx nky k) q'

lemma formFactorGrid_def (k : KGrid nkx nky) (q' : ℤ × ℤ) :
    S.formFactorGrid k q' = S.formFactor (liftKGrid nkx nky k) q' := by rfl

lemma formFactor_eq_formFactorGrid [NeZero nkx] [NeZero nky] (p q' : ℤ × ℤ) :
    S.formFactor p q' = S.formFactorGrid (toKGrid nkx nky p) q' := by
  rcases exists_recipLift_sub_liftKGrid nkx nky p with ⟨G, hG⟩
  conv_lhs => rw [hG]
  exact S.formFactor_shift _ q' G

@[simp]
lemma formFactorGrid_zero (k : KGrid nkx nky) : S.formFactorGrid k 0 = 1 :=
  S.formFactor_zero _

theorem formFactorGrid_conjTranspose [NeZero nkx] [NeZero nky] (k : KGrid nkx nky) (q' : ℤ × ℤ) :
    (S.formFactorGrid k q')ᴴ = S.formFactorGrid (k + toKGrid nkx nky q') (-q') := by
  rw [formFactorGrid_def, S.formFactor_conjTranspose, S.formFactor_eq_formFactorGrid,
    map_add, toKGrid_liftKGrid]

end FlatBandSystem

end FlatBandSystemSection

section ExpandedMatricesBasic

variable {M nkx nky : ℕ}

/-- Extract the `(k, k')` `(2M) × (2M)` momentum block `P(k, k')` of a matrix indexed by
`ModeIndex M nkx nky`. -/
def block (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ)
    (k k' : KGrid nkx nky) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ :=
  Matrix.of fun m n ↦ P ⟨m, k⟩ ⟨n, k'⟩

lemma block_def (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ)
    (k k' : KGrid nkx nky) :
    block P k k' = Matrix.of fun m n ↦ P ⟨m, k⟩ ⟨n, k'⟩ := by rfl

@[simp]
lemma block_apply (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ)
    (k k' : KGrid nkx nky) (m n : Fin (2 * M)) :
    block P k k' m n = P ⟨m, k⟩ ⟨n, k'⟩ := by rfl

lemma block_ext {P₁ P₂ : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (h : ∀ k k', block P₁ k k' = block P₂ k k') : P₁ = P₂ := by
  ext ⟨m, k⟩ ⟨n, k'⟩
  exact congrFun (congrFun (h k k') m) n

/-- Translation invariance of a 1-RDM: `P(k, k') = 0` whenever `k ≠ k'`. -/
def IsTranslationInvariant
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) : Prop :=
  ∀ k k' : KGrid nkx nky, k ≠ k' → block P k k' = 0

lemma isTranslationInvariant_iff
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    IsTranslationInvariant P ↔ ∀ k k' : KGrid nkx nky, k ≠ k' → block P k k' = 0 := by rfl

/-- The shifted 1-RDM `Q = P - (1/2) I`. -/
noncomputable def shiftedOneRDM
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ :=
  P - (1 / 2 : ℂ) • (1 : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ)

lemma shiftedOneRDM_def
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    shiftedOneRDM P =
      P - (1 / 2 : ℂ) • (1 : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) := by rfl

theorem shiftedOneRDM_isHermitian
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hH : P.IsHermitian) : (shiftedOneRDM P).IsHermitian := by
  rw [shiftedOneRDM_def, Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

theorem shiftedOneRDM_mul_self [NeZero nkx] [NeZero nky]
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hIdem : P * P = P) :
    shiftedOneRDM P * shiftedOneRDM P =
      (1 / 4 : ℂ) • (1 : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) := by
  rw [shiftedOneRDM_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hIdem,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The momentum shift matrix `π_{q'} = ∑_{k, m} |m, k⟩⟨m, k + q'|`. -/
def momentumShift (q' : ℤ × ℤ) :
    Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ :=
  Matrix.of fun a b ↦
    if a.band = b.band ∧ b.mom = a.mom + toKGrid nkx nky q' then 1 else 0

lemma momentumShift_def (q' : ℤ × ℤ) :
    momentumShift (M := M) (nkx := nkx) (nky := nky) q' = Matrix.of fun a b ↦
      if a.band = b.band ∧ b.mom = a.mom + toKGrid nkx nky q' then 1 else 0 := by rfl

@[simp]
lemma momentumShift_apply (q' : ℤ × ℤ) (a b : ModeIndex M nkx nky) :
    momentumShift q' a b =
      if a.band = b.band ∧ b.mom = a.mom + toKGrid nkx nky q' then 1 else 0 := by rfl

@[simp]
lemma momentumShift_conjTranspose (q' : ℤ × ℤ) :
    (momentumShift (M := M) (nkx := nkx) (nky := nky) q')ᴴ = momentumShift (-q') := by
  ext a b
  simp only [Matrix.conjTranspose_apply, momentumShift_apply, map_neg]
  have hiff : (b.band = a.band ∧ a.mom = b.mom + toKGrid nkx nky q') ↔
      (a.band = b.band ∧ b.mom = a.mom + -toKGrid nkx nky q') := by
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨h1.symm, by rw [h2]; abel⟩
    · exact ⟨h1.symm, by rw [h2]; abel⟩
  split_ifs with h1 h2 h3
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · exact star_zero ℂ

end ExpandedMatricesBasic

section ExpandedMatricesAndHamiltonian

universe u

variable {M nkx nky : ℕ} [NeZero nkx] [NeZero nky]
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

lemma momentumShift_mul_conjTranspose (q' : ℤ × ℤ) :
    momentumShift (M := M) (nkx := nkx) (nky := nky) q' *
      (momentumShift q')ᴴ = 1 := by
  ext ⟨m, k⟩ ⟨n, k'⟩
  rw [momentumShift_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ x : ModeIndex M nkx nky,
      momentumShift q' ⟨m, k⟩ x * momentumShift (-q') x ⟨n, k'⟩ =
      momentumShift q' ⟨m, k⟩ ⟨m, k + toKGrid nkx nky q'⟩ *
        momentumShift (-q') ⟨m, k + toKGrid nkx nky q'⟩ ⟨n, k'⟩ := by
    refine Finset.sum_eq_single (⟨m, k + toKGrid nkx nky q'⟩ : ModeIndex M nkx nky) ?_ (by simp)
    intro x _ hx
    simp only [momentumShift_apply]
    split_ifs with h <;> first | exact absurd (ModeIndex.ext h.1.symm h.2) hx | simp
  rw [hsum]
  simp only [momentumShift_apply, map_neg, true_and, ↓reduceIte, one_mul, ModeIndex.ext_iff]
  have hmom : k' = k + toKGrid nkx nky q' + -toKGrid nkx nky q' ↔ k = k' := by
    rw [add_neg_cancel_right, eq_comm]
  simp only [hmom]

lemma momentumShift_conjTranspose_mul (q' : ℤ × ℤ) :
    (momentumShift (M := M) (nkx := nkx) (nky := nky) q')ᴴ *
      momentumShift q' = 1 := by
  have h := momentumShift_mul_conjTranspose (M := M) (nkx := nkx) (nky := nky) (-q')
  rwa [momentumShift_conjTranspose, neg_neg, ← momentumShift_conjTranspose] at h

/-- Block-diagonal expanded form factor matrix `Λ(q') = ⨁_{k ∈ K} Λ_k(q')`. -/
noncomputable def blockFormFactor (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ :=
  Matrix.of fun a b ↦
    if a.mom = b.mom then S.formFactorGrid a.mom q' a.band b.band else 0

omit [NeZero nkx] [NeZero nky] in
lemma blockFormFactor_def (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    blockFormFactor S q' = Matrix.of fun a b ↦
      if a.mom = b.mom then S.formFactorGrid a.mom q' a.band b.band else 0 := by rfl

omit [NeZero nkx] [NeZero nky] in
@[simp]
lemma blockFormFactor_apply (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ)
    (a b : ModeIndex M nkx nky) :
    blockFormFactor S q' a b =
      if a.mom = b.mom then S.formFactorGrid a.mom q' a.band b.band else 0 := by rfl

/-- The combined form-factor shift matrix `A(q') = Λ(q') π_{q'}`. -/
noncomputable def shiftedFormFactor (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ :=
  blockFormFactor S q' * momentumShift q'

lemma shiftedFormFactor_def (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    shiftedFormFactor S q' = blockFormFactor S q' * momentumShift q' := by rfl

lemma shiftedFormFactor_apply (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ)
    (a b : ModeIndex M nkx nky) :
    shiftedFormFactor S q' a b =
      if b.mom = a.mom + toKGrid nkx nky q' then
        S.formFactorGrid a.mom q' a.band b.band
      else 0 := by
  rw [shiftedFormFactor_def, Matrix.mul_apply]
  have hsum : ∑ x : ModeIndex M nkx nky,
      blockFormFactor S q' a x * momentumShift q' x b =
      blockFormFactor S q' a ⟨b.band, a.mom⟩ * momentumShift q' ⟨b.band, a.mom⟩ b := by
    refine Finset.sum_eq_single (⟨b.band, a.mom⟩ : ModeIndex M nkx nky) ?_ (by simp)
    intro x _ hx
    by_cases h1 : a.mom = x.mom
    · by_cases h2 : x.band = b.band
      · exfalso; exact hx (ModeIndex.ext h2 h1.symm)
      · simp [momentumShift_apply, h2]
    · simp [blockFormFactor_apply, h1]
  rw [hsum, blockFormFactor_apply, momentumShift_apply]
  simp

@[simp]
lemma shiftedFormFactor_zero (S : FlatBandSystem M nkx nky ℋ) :
    shiftedFormFactor S 0 = 1 := by
  ext ⟨m, k⟩ ⟨n, k'⟩
  rw [shiftedFormFactor_apply, Matrix.one_apply, map_zero, add_zero, S.formFactorGrid_zero,
    Matrix.one_apply]
  simp only [ModeIndex.ext_iff]
  by_cases hk : k' = k
  · subst hk
    by_cases hm : m = n <;> simp [hm]
  · simp [hk, Ne.symm hk]

/-- Adjoint symmetry of the shifted form factor matrix: `(Λ(q') π_{q'})† = Λ(-q') π_{-q'}`. -/
@[simp]
theorem shiftedFormFactor_conjTranspose (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    (shiftedFormFactor S q')ᴴ = shiftedFormFactor S (-q') := by
  ext a b
  rw [Matrix.conjTranspose_apply, shiftedFormFactor_apply, shiftedFormFactor_apply, map_neg]
  have hiff : a.mom = b.mom + toKGrid nkx nky q' ↔ b.mom = a.mom + -toKGrid nkx nky q' := by
    constructor <;> intro h <;> rw [h] <;> abel
  split_ifs with h1 h2 h3
  · have hct := congrFun (congrFun (S.formFactorGrid_conjTranspose b.mom q') a.band) b.band
    rw [Matrix.conjTranspose_apply, ← h1] at hct
    exact hct
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · exact star_zero ℂ

lemma trace_shiftedFormFactor (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    (shiftedFormFactor S q').trace =
      if isRecip nkx nky q' then ∑ k : KGrid nkx nky, (S.formFactorGrid k q').trace else 0 := by
  simp only [Matrix.trace, Matrix.diag, shiftedFormFactor_apply]
  by_cases hq : isRecip nkx nky q'
  · simp only [hq, ↓reduceIte]
    have hq0 : toKGrid nkx nky q' = 0 := hq
    simp only [hq0, add_zero, ↓reduceIte]
    rw [Fintype.sum_equiv modeIndexEquiv
      (fun x : ModeIndex M nkx nky ↦ S.formFactorGrid x.mom q' x.band x.band)
      (fun p ↦ S.formFactorGrid p.2 q' p.1 p.1) (fun _ ↦ rfl),
      Fintype.sum_prod_type_right]
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : a.mom ≠ a.mom + toKGrid nkx nky q' := by
      intro heq
      apply hq
      exact add_left_cancel (heq.symm.trans (add_zero a.mom).symm)
    simp only [hne, ↓reduceIte]

/-- The many-body density operator `ρ̂(q')`:
`ρ̂(q') = ∑_{k, m, n} [Λ_k(q')]_{mn} (f†_{m, k} f_{n, k + q'} - (1/2) δ_{mn} δ_{q' ∈ Γ*})`. -/
noncomputable def densityOp (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    FermionicFock (ModeIndex M nkx nky) →ₗ[ℂ] FermionicFock (ModeIndex M nkx nky) :=
  shiftedOneBodyOp (shiftedFormFactor S q')

lemma densityOp_def (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    densityOp S q' = shiftedOneBodyOp (shiftedFormFactor S q') := by rfl

/-- Adjoint relation `ρ̂(q')† = ρ̂(-q')` for the flat-band density operators. -/
@[simp]
theorem adjoint_densityOp (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ) :
    LinearMap.adjoint (densityOp S q') = densityOp S (-q') := by
  rw [densityOp_def, densityOp_def, adjoint_shiftedOneBodyOp, shiftedFormFactor_conjTranspose]

/-- At zero momentum transfer `q' = 0`, `ρ̂(0) = N̂ - (M N_k) I`. -/
theorem densityOp_zero (S : FlatBandSystem M nkx nky ℋ) :
    densityOp S 0 =
      fermionNumber - ((M * nkx * nky : ℕ) : ℂ) • LinearMap.id := by
  rw [densityOp_def, shiftedOneBodyOp_def, shiftedFormFactor_zero, fermionNumber_def]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · simp
  · congr 1
    rw [Matrix.trace_one, card_modeIndex]
    push_cast
    ring

/-- Positive radially symmetric Coulomb interaction potential `V̂(q') > 0` with unit-cell area
`|Ω| > 0` and summable weighted form factors for the flat-band interacting Hamiltonian. -/
structure CoulombPotential (S : FlatBandSystem M nkx nky ℋ) where
  /-- Area `|Ω| > 0` of the moiré real-space unit cell. -/
  omegaArea : ℝ
  /-- Positivity of `|Ω|`. -/
  omegaArea_pos : 0 < omegaArea
  /-- Fourier transform `V̂(q')` of the interaction potential on `K + Γ*`. -/
  hatV : (ℤ × ℤ) → ℝ
  /-- Strict positivity `V̂(q') > 0` for all `q' ∈ K + Γ*`. -/
  hatV_pos : ∀ q' : ℤ × ℤ, 0 < hatV q'
  /-- Evenness `V̂(-q') = V̂(q')` from radial symmetry of `V`. -/
  hatV_even : ∀ q' : ℤ × ℤ, hatV (-q') = hatV q'
  /-- Summability of `V̂(q') ‖Λ(q') π_{q'}‖_F^2`, ensuring convergence of the FBI Hamiltonian and
  its Hartree-Fock energy series. -/
  summable_weighted_normSq :
    Summable fun q' : ℤ × ℤ ↦
      hatV q' * (∑ a : ModeIndex M nkx nky, ∑ b : ModeIndex M nkx nky,
        Complex.normSq (shiftedFormFactor S q' a b))

private lemma norm_entry_le_frobenius
    (X : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ)
    (a b : ModeIndex M nkx nky) : ‖X a b‖ ≤ ‖X‖ := by
  have hsq : ‖X a b‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← Complex.normSq_eq_norm_sq]
    have hb : Complex.normSq (X a b) ≤ ∑ j, Complex.normSq (X a j) :=
      Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (X a j)) (Finset.mem_univ b)
    have ha : ∑ j, Complex.normSq (X a j) ≤ ∑ i, ∑ j, Complex.normSq (X i j) :=
      Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (X i j)) (Finset.mem_univ a)
    exact hb.trans ha
  nlinarith [norm_nonneg (X a b), norm_nonneg X]

private lemma norm_shiftedOneBodyOp_le :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (X : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ)
        (ψ : FermionicFock (ModeIndex M nkx nky)),
        ‖shiftedOneBodyOp X ψ‖ ≤ K * ‖X‖ * ‖ψ‖ := by
  let K : ℝ :=
    (∑ a : ModeIndex M nkx nky, ∑ b : ModeIndex M nkx nky,
      ‖(fermionCreate a ∘ₗ fermionAnnihilate b).toContinuousLinearMap‖) +
    (1 / 2 : ℝ) * (Fintype.card (ModeIndex M nkx nky) : ℝ)
  have hK : 0 ≤ K := by
    refine add_nonneg ?_ (by positivity)
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨K, hK, fun X ψ ↦ ?_⟩
  rw [shiftedOneBodyOp_def, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  have h1 : ‖∑ a : ModeIndex M nkx nky,
      (∑ b : ModeIndex M nkx nky, X a b • (fermionCreate a ∘ₗ fermionAnnihilate b)) ψ‖ ≤
      (∑ a : ModeIndex M nkx nky, ∑ b : ModeIndex M nkx nky,
        ‖(fermionCreate a ∘ₗ fermionAnnihilate b).toContinuousLinearMap‖) * ‖X‖ * ‖ψ‖ := by
    calc ‖∑ a : ModeIndex M nkx nky,
            (∑ b : ModeIndex M nkx nky, X a b • (fermionCreate a ∘ₗ fermionAnnihilate b)) ψ‖
        ≤ ∑ a : ModeIndex M nkx nky,
            ‖(∑ b : ModeIndex M nkx nky, X a b • (fermionCreate a ∘ₗ fermionAnnihilate b)) ψ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : ModeIndex M nkx nky, ∑ b : ModeIndex M nkx nky,
            ‖X a b • (fermionCreate a ∘ₗ fermionAnnihilate b) ψ‖ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [LinearMap.sum_apply]
          exact norm_sum_le _ _
      _ ≤ ∑ a : ModeIndex M nkx nky, ∑ b : ModeIndex M nkx nky,
            ‖(fermionCreate a ∘ₗ fermionAnnihilate b).toContinuousLinearMap‖ * ‖X‖ * ‖ψ‖ := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [norm_smul]
          have hle1 : ‖X a b‖ ≤ ‖X‖ := norm_entry_le_frobenius X a b
          have hle2 : ‖(fermionCreate a ∘ₗ fermionAnnihilate b) ψ‖ ≤
              ‖(fermionCreate a ∘ₗ fermionAnnihilate b).toContinuousLinearMap‖ * ‖ψ‖ :=
            ContinuousLinearMap.le_opNorm
              (fermionCreate a ∘ₗ fermionAnnihilate b).toContinuousLinearMap ψ
          calc ‖X a b‖ * ‖(fermionCreate a ∘ₗ fermionAnnihilate b) ψ‖
              ≤ ‖X‖ * (‖(fermionCreate a ∘ₗ fermionAnnihilate b).toContinuousLinearMap‖ * ‖ψ‖) :=
                mul_le_mul hle1 hle2 (norm_nonneg _) (norm_nonneg _)
            _ = ‖(fermionCreate a ∘ₗ fermionAnnihilate b).toContinuousLinearMap‖ * ‖X‖ * ‖ψ‖ := by
                ring
      _ = (∑ a : ModeIndex M nkx nky, ∑ b : ModeIndex M nkx nky,
            ‖(fermionCreate a ∘ₗ fermionAnnihilate b).toContinuousLinearMap‖) * ‖X‖ * ‖ψ‖ := by
          simp_rw [← Finset.sum_mul]
  have h2 : ‖((1 / 2 : ℂ) * X.trace) • ψ‖ ≤
      ((1 / 2 : ℝ) * (Fintype.card (ModeIndex M nkx nky) : ℝ)) * ‖X‖ * ‖ψ‖ := by
    rw [norm_smul, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have htr : ‖X.trace‖ ≤ (Fintype.card (ModeIndex M nkx nky) : ℝ) * ‖X‖ := by
      calc ‖X.trace‖ = ‖∑ a : ModeIndex M nkx nky, X a a‖ := rfl
        _ ≤ ∑ a : ModeIndex M nkx nky, ‖X a a‖ := norm_sum_le _ _
        _ ≤ ∑ _a : ModeIndex M nkx nky, ‖X‖ :=
            Finset.sum_le_sum fun a _ ↦ norm_entry_le_frobenius X a a
        _ = (Fintype.card (ModeIndex M nkx nky) : ℝ) * ‖X‖ := by simp
    rw [hhalf]
    have := mul_le_mul_of_nonneg_left htr (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have := mul_le_mul_of_nonneg_right this (norm_nonneg ψ)
    linarith
  calc ‖(∑ a, (∑ b, X a b • (fermionCreate a ∘ₗ fermionAnnihilate b)) ψ) -
          ((1 / 2 : ℂ) * X.trace) • ψ‖
      ≤ ‖∑ a, (∑ b, X a b • (fermionCreate a ∘ₗ fermionAnnihilate b)) ψ‖ +
          ‖((1 / 2 : ℂ) * X.trace) • ψ‖ := norm_sub_le _ _
    _ ≤ K * ‖X‖ * ‖ψ‖ := by dsimp only [K]; linarith

lemma norm_densityOp_le (S : FlatBandSystem M nkx nky ℋ) (q' : ℤ × ℤ)
    (Φ : FermionicFock (ModeIndex M nkx nky)) :
    let A := shiftedFormFactor S q'
    ∃ C : ℝ, 0 ≤ C ∧
      ‖(densityOp S q' ∘ₗ densityOp S (-q')) Φ‖ ≤
        C * (∑ a : ModeIndex M nkx nky, ∑ b : ModeIndex M nkx nky,
          Complex.normSq (A a b)) * ‖Φ‖ := by
  intro A
  rcases norm_shiftedOneBodyOp_le (M := M) (nkx := nkx) (nky := nky) with ⟨K, hK, hbound⟩
  have hnorm_sq : ‖A‖ ^ 2 = ∑ a, ∑ b, Complex.normSq (A a b) :=
    Matrix.frobenius_norm_sq_eq_sum_normSq A
  have hA_adj : ‖Aᴴ‖ = ‖A‖ := by
    have hsq : ‖Aᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Matrix.conjTranspose_apply]
    nlinarith [norm_nonneg A, norm_nonneg Aᴴ]
  refine ⟨K ^ 2, sq_nonneg _, ?_⟩
  rw [← hnorm_sq, LinearMap.comp_apply, densityOp_def, densityOp_def,
    ← shiftedFormFactor_conjTranspose]
  calc ‖shiftedOneBodyOp A (shiftedOneBodyOp Aᴴ Φ)‖
      ≤ K * ‖A‖ * ‖shiftedOneBodyOp Aᴴ Φ‖ := hbound A _
    _ ≤ K * ‖A‖ * (K * ‖Aᴴ‖ * ‖Φ‖) := by gcongr; exact hbound Aᴴ Φ
    _ = K ^ 2 * ‖A‖ ^ 2 * ‖Φ‖ := by rw [hA_adj]; ring

/-- Summability of the operator terms `V̂(q') ρ̂(q') ρ̂(-q') Φ` for every Fock state `Φ`. -/
theorem summable_fbiTerm (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (Φ : FermionicFock (ModeIndex M nkx nky)) :
    Summable fun q' : ℤ × ℤ ↦
      (V.hatV q' : ℂ) • (densityOp S q' ∘ₗ densityOp S (-q')) Φ := by
  rcases norm_shiftedOneBodyOp_le (M := M) (nkx := nkx) (nky := nky) with ⟨K, hK, hbound⟩
  refine Summable.of_norm_bounded (g := fun q' ↦ (K ^ 2 * ‖Φ‖) *
    (V.hatV q' * ∑ a, ∑ b, Complex.normSq (shiftedFormFactor S q' a b))) ?_ ?_
  · exact V.summable_weighted_normSq.mul_left _
  · intro q'
    set A := shiftedFormFactor S q'
    have hnorm_sq : ‖A‖ ^ 2 = ∑ a, ∑ b, Complex.normSq (A a b) :=
      Matrix.frobenius_norm_sq_eq_sum_normSq A
    have hA_adj : ‖Aᴴ‖ = ‖A‖ := by
      have hsq : ‖Aᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp [Matrix.conjTranspose_apply]
      nlinarith [norm_nonneg A, norm_nonneg Aᴴ]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (V.hatV_pos q').le, ← hnorm_sq,
      LinearMap.comp_apply, densityOp_def, densityOp_def, ← shiftedFormFactor_conjTranspose]
    have hle : ‖shiftedOneBodyOp A (shiftedOneBodyOp Aᴴ Φ)‖ ≤ K ^ 2 * ‖A‖ ^ 2 * ‖Φ‖ := by
      calc ‖shiftedOneBodyOp A (shiftedOneBodyOp Aᴴ Φ)‖
          ≤ K * ‖A‖ * ‖shiftedOneBodyOp Aᴴ Φ‖ := hbound A _
        _ ≤ K * ‖A‖ * (K * ‖Aᴴ‖ * ‖Φ‖) := by gcongr; exact hbound Aᴴ Φ
        _ = K ^ 2 * ‖A‖ ^ 2 * ‖Φ‖ := by rw [hA_adj]; ring
    calc V.hatV q' * ‖shiftedOneBodyOp A (shiftedOneBodyOp Aᴴ Φ)‖
        ≤ V.hatV q' * (K ^ 2 * ‖A‖ ^ 2 * ‖Φ‖) :=
          mul_le_mul_of_nonneg_left hle (V.hatV_pos q').le
      _ = K ^ 2 * ‖Φ‖ * (V.hatV q' * ‖A‖ ^ 2) := by ring

/-- The flat-band interacting (FBI) Hamiltonian `Ĥ_FBI`:
`Ĥ_FBI Φ = (N_k |Ω|)⁻¹ ∑'_{q' ∈ K + Γ*} V̂(q') ρ̂(q') ρ̂(-q') Φ`. -/
noncomputable def fbiHamiltonian (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S) :
    FermionicFock (ModeIndex M nkx nky) →ₗ[ℂ] FermionicFock (ModeIndex M nkx nky) where
  toFun Φ := (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) •
    ∑' q' : ℤ × ℤ, (V.hatV q' : ℂ) • (densityOp S q' ∘ₗ densityOp S (-q')) Φ
  map_add' Φ₁ Φ₂ := by
    simp only [map_add, smul_add]
    rw [Summable.tsum_add (summable_fbiTerm S V Φ₁) (summable_fbiTerm S V Φ₂), smul_add]
  map_smul' c Φ := by
    simp only [map_smul, RingHom.id_apply, smul_comm _ c]
    have hsmul :
        HasSum (fun q' : ℤ × ℤ ↦ c • ((V.hatV q' : ℂ) • (densityOp S q' ∘ₗ densityOp S (-q')) Φ))
          (c • ∑' q' : ℤ × ℤ, (V.hatV q' : ℂ) • (densityOp S q' ∘ₗ densityOp S (-q')) Φ) :=
      (summable_fbiTerm S V Φ).hasSum.const_smul c
    rw [hsmul.tsum_eq, smul_comm]

lemma fbiHamiltonian_apply (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (Φ : FermionicFock (ModeIndex M nkx nky)) :
    fbiHamiltonian S V Φ = (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) •
      ∑' q' : ℤ × ℤ, (V.hatV q' : ℂ) • (densityOp S q' ∘ₗ densityOp S (-q')) Φ := by rfl

/-- Expectation value of `Ĥ_FBI` as a sum of nonnegative terms `V̂(q') ‖ρ̂(-q') Φ‖^2`. -/
theorem inner_fbiHamiltonian_eq_tsum (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (Φ : FermionicFock (ModeIndex M nkx nky)) :
    ⟪Φ, fbiHamiltonian S V Φ⟫_ℂ =
      (((((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ : ℝ) : ℂ) *
        ∑' q' : ℤ × ℤ, ((V.hatV q' * ‖densityOp S (-q') Φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [fbiHamiltonian_apply, inner_smul_right]
  congr 1
  have hhas := (summable_fbiTerm S V Φ).hasSum
  have hinner := hhas.map (innerSL ℂ Φ) (innerSL ℂ Φ).continuous
  change ((innerSL ℂ) Φ) _ = _
  rw [← hinner.tsum_eq]
  refine tsum_congr fun q' ↦ ?_
  simp only [Function.comp_apply, innerSL_apply_apply, inner_smul_right, LinearMap.comp_apply]
  rw [← LinearMap.adjoint_inner_left, adjoint_densityOp, inner_self_eq_norm_sq_to_K]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rfl

/-- The FBI Hamiltonian is positive semidefinite: `0 ≤ (⟪Φ, Ĥ_FBI Φ⟫).re`. -/
theorem re_inner_fbiHamiltonian_nonneg (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (Φ : FermionicFock (ModeIndex M nkx nky)) :
    0 ≤ (⟪Φ, fbiHamiltonian S V Φ⟫_ℂ).re := by
  rw [inner_fbiHamiltonian_eq_tsum S V Φ, ← Complex.ofReal_tsum, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have hpref : 0 ≤ (((nkx * nky : ℕ) : ℝ) * V.omegaArea)⁻¹ := by
    positivity [V.omegaArea_pos]
  refine mul_nonneg hpref (tsum_nonneg fun q' ↦ ?_)
  exact mul_nonneg (V.hatV_pos q').le (sq_nonneg _)

/-- A zero-energy many-body ground state of the frustration-free FBI Hamiltonian. -/
def IsManyBodyGroundState (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (Φ : FermionicFock (ModeIndex M nkx nky)) : Prop :=
  ⟪Φ, fbiHamiltonian S V Φ⟫_ℂ = 0

lemma isManyBodyGroundState_iff (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (Φ : FermionicFock (ModeIndex M nkx nky)) :
    IsManyBodyGroundState S V Φ ↔ ⟪Φ, fbiHamiltonian S V Φ⟫_ℂ = 0 := by rfl

/-- `P` is the 1-RDM of a half-filled Hartree-Fock ground state of the frustration-free FBI
Hamiltonian `Ĥ_FBI`. -/
def IsHFGroundState (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) : Prop :=
  ∃ v : Fin (M * nkx * nky) → EuclideanSpace ℂ (ModeIndex M nkx nky),
    Orthonormal ℂ v ∧ oneRDM (slaterDet v) = P ∧
      IsManyBodyGroundState S V (slaterDet v)

lemma isHFGroundState_iff (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    (P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ) :
    IsHFGroundState S V P ↔
      ∃ v : Fin (M * nkx * nky) → EuclideanSpace ℂ (ModeIndex M nkx nky),
        Orthonormal ℂ v ∧ oneRDM (slaterDet v) = P ∧
          IsManyBodyGroundState S V (slaterDet v) := by rfl

end ExpandedMatricesAndHamiltonian

end Papers.arxiv_2403_19890
