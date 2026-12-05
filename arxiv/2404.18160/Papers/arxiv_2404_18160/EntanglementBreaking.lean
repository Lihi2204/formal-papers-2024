module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18160.Channels

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# $U$-Entanglement Breaking Maps and $(U_A, U_B)$-Holevo Form

Formalization of Section 6 (`\label{sec5}`) of Bag, Rohilla, and Trivedi,
*Quantum $U$-channels on $S$-spaces* (`arXiv:2404.18160v1`):

1. **POVMs, $U_A$-POVMs, Holevo form, and $(U_A, U_B)$-Holevo form (lines 531–546)**:
   - Positive operator valued measures (`IsPOVM`) and Holevo-form channels (`IsHolevoForm`).
   - $U_A$-POVMs (`IsUPOVM`) and $(U_A, U_B)$-Holevo form (`IsUHolevoForm`).
   - Entanglement breaking maps (`IsEntanglementBreaking`) and $(U_A, U_B)$-entanglement
     breaking maps (`IsUEntanglementBreaking`).
2. **Horodecki–Shor–Ruskai Theorem 4 (proved in full under standard Lean axioms)**:
   - A quantum channel $\phi : M_A \to M_B$ is entanglement breaking if and only if $\phi$ admits
     a Holevo form $\phi(\rho) = \sum_{k} R_k \mathrm{Tr}(E_k \rho)$.
3. **Theorem 6.3 (`\label{thrm}`, lines 548–570)**:
   - A quantum $(U_A, U_B)$-channel $\psi : M_A \to M_B$ is $(U_A, U_B)$-entanglement breaking if
     and only if $\psi$ admits a $(U_A, U_B)$-Holevo form
     $\psi(\rho) = \sum_{k} D_k \mathrm{Tr}(F_k \rho)$.
4. **Remark 6.4 (lines 571–573)**:
   - $\phi$ is positive iff $\psi = \mathrm{uTwist}\,U_A\,U_B\,\phi$ is $(U_A, U_B)$-positive.
   - Composition compatibility: $\theta \circ \phi$ is CP iff $\omega \circ \psi$ is
     $(U_A, U_C)$-CP.
   - $\phi$ is entanglement breaking iff $\psi = \mathrm{uTwist}\,U_A\,U_B\,\phi$ is
     $(U_A, U_B)$-entanglement breaking.

## Main declarations

- `Papers.«arxiv-2404.18160».Mat.IsPOVM`,
  `Papers.«arxiv-2404.18160».Mat.IsUPOVM`,
  `Papers.«arxiv-2404.18160».Mat.IsHolevoForm`,
  `Papers.«arxiv-2404.18160».Mat.IsUHolevoForm`: POVMs and Holevo forms.
- `Papers.«arxiv-2404.18160».Mat.idKronMap`,
  `Papers.«arxiv-2404.18160».Mat.IsEntanglementBreaking`,
  `Papers.«arxiv-2404.18160».Mat.IsUEntanglementBreaking`: entanglement breaking and
  $(U_A, U_B)$-entanglement breaking maps.
- `Papers.«arxiv-2404.18160».Mat.isEntanglementBreaking_iff_isHolevoForm`: Horodecki–Shor–Ruskai
  equivalence under standard Lean axioms.
- `Papers.«arxiv-2404.18160».Mat.isUEntanglementBreaking_iff_isUHolevoForm`: Theorem 6.3
  (`\label{thrm}`).
- Inside `Papers.«arxiv-2404.18160».Mat`:
  `IsPositive`, `IsU1U2Positive`, `isPositive_iff_isU1U2Positive_uTwist`,
  `comp_isCompletelyPositive_iff_uTwist_comp_isCompletelyUPositive`,
  `forall_comp_isCompletelyPositive_iff_forall_comp_isCompletelyUPositive`,
  `isEntanglementBreaking_iff_isUEntanglementBreaking_uTwist`: Remark 6.4.

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- Definitions 6.1–6.2 (lines 531–546): `IsPOVM`, `IsUPOVM`, `IsHolevoForm`, `IsUHolevoForm`,
  `IsEntanglementBreaking`, `IsUEntanglementBreaking`.
- Cited Horodecki–Shor–Ruskai equivalence (lines 558, 569):
  `isEntanglementBreaking_iff_isHolevoForm`.
- Theorem 6.3 (`\label{thrm}`, lines 548–570): `idKronMap_uUntwist`,
  `isUEntanglementBreaking_iff_isEntanglementBreaking_uUntwist`,
  `isUHolevoForm_iff_isHolevoForm_uUntwist`, `isUEntanglementBreaking_iff_isUHolevoForm`.
- Remark 6.4 (lines 571–573): `IsPositive`, `IsU1U2Positive`,
  `isPositive_iff_isU1U2Positive_uTwist`,
  `comp_isCompletelyPositive_iff_uTwist_comp_isCompletelyUPositive`,
  `forall_comp_isCompletelyPositive_iff_forall_comp_isCompletelyUPositive`,
  `isEntanglementBreaking_iff_isUEntanglementBreaking_uTwist`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2404_18160

namespace Mat

section EntanglementBreaking

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma ofReal_nonneg_of_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

/-! ### POVMs, Holevo form, and entanglement breaking channels (Definitions 6.1–6.2) -/

/-- A finite family $\{E_k\}_{k \in \mathrm{Fin}\,r}$ in $M_m(\mathbb{C})$ is a **POVM**
(positive operator valued measure) if each $E_k \ge 0$ and $\sum_k E_k = I_m$ (line 533). -/
def IsPOVM [DecidableEq m] {r : ℕ} (E : Fin r → CStarMatrix m m ℂ) : Prop :=
  (∀ k, 0 ≤ E k) ∧ ∑ k : Fin r, E k = 1

/-- Unfolding characterization of `IsPOVM`. -/
@[simp, grind =]
theorem isPOVM_iff [DecidableEq m] {r : ℕ} (E : Fin r → CStarMatrix m m ℂ) :
    IsPOVM E ↔ (∀ k, 0 ≤ E k) ∧ ∑ k : Fin r, E k = 1 :=
  Iff.rfl

/-- A finite family $\{F_k\}_{k \in \mathrm{Fin}\,r}$ in $M_m(\mathbb{C})$ is a **$U_A$-POVM**
if each $F_k U_A \ge 0$ and $\sum_k F_k U_A = I_m$ (line 537). -/
def IsUPOVM [DecidableEq m] (U_A : unitary (CStarMatrix m m ℂ)) {r : ℕ}
    (F : Fin r → CStarMatrix m m ℂ) : Prop :=
  (∀ k, 0 ≤ F k * (U_A : CStarMatrix m m ℂ)) ∧
    ∑ k : Fin r, F k * (U_A : CStarMatrix m m ℂ) = 1

/-- Unfolding characterization of `IsUPOVM`. -/
@[simp, grind =]
theorem isUPOVM_iff [DecidableEq m] (U_A : unitary (CStarMatrix m m ℂ)) {r : ℕ}
    (F : Fin r → CStarMatrix m m ℂ) :
    IsUPOVM U_A F ↔
      (∀ k, 0 ≤ F k * (U_A : CStarMatrix m m ℂ)) ∧
        ∑ k : Fin r, F k * (U_A : CStarMatrix m m ℂ) = 1 :=
  Iff.rfl

/-- A linear map $\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is in **Holevo form** if there
exist density matrices $R_k \in M_n(\mathbb{C})$ and a POVM $\{E_k\}$ in $M_m(\mathbb{C})$ such
that $\phi(\rho) = \sum_k \mathrm{Tr}(E_k \rho) R_k$ (lines 532–534). -/
def IsHolevoForm [DecidableEq m] (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∃ (r : ℕ) (R : Fin r → CStarMatrix n n ℂ) (E : Fin r → CStarMatrix m m ℂ),
    (∀ k, IsQuantumState (R k)) ∧ IsPOVM E ∧
    ∀ ρ : CStarMatrix m m ℂ, φ ρ = ∑ k : Fin r, cstarTrace (E k * ρ) • R k

/-- Unfolding characterization of `IsHolevoForm`. -/
@[simp, grind =]
theorem isHolevoForm_iff [DecidableEq m] (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsHolevoForm φ ↔
      ∃ (r : ℕ) (R : Fin r → CStarMatrix n n ℂ) (E : Fin r → CStarMatrix m m ℂ),
        (∀ k, IsQuantumState (R k)) ∧ IsPOVM E ∧
        ∀ ρ : CStarMatrix m m ℂ, φ ρ = ∑ k : Fin r, cstarTrace (E k * ρ) • R k :=
  Iff.rfl

/-- A linear map $\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is in **$(U_A, U_B)$-Holevo form**
if $\psi(\rho) = \sum_k \mathrm{Tr}(F_k \rho) D_k$ where each $D_k$ is a quantum $U_B$-state and
$\{F_k\}$ is a $U_A$-POVM (Definition 6.2(2), lines 541–545). -/
def IsUHolevoForm [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∃ (r : ℕ) (D : Fin r → CStarMatrix n n ℂ) (F : Fin r → CStarMatrix m m ℂ),
    (∀ k, IsQuantumUState U_B (D k)) ∧ IsUPOVM U_A F ∧
    ∀ ρ : CStarMatrix m m ℂ, ψ ρ = ∑ k : Fin r, cstarTrace (F k * ρ) • D k

/-- Unfolding characterization of `IsUHolevoForm`. -/
@[simp, grind =]
theorem isUHolevoForm_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsUHolevoForm U_A U_B ψ ↔
      ∃ (r : ℕ) (D : Fin r → CStarMatrix n n ℂ) (F : Fin r → CStarMatrix m m ℂ),
        (∀ k, IsQuantumUState U_B (D k)) ∧ IsUPOVM U_A F ∧
        ∀ ρ : CStarMatrix m m ℂ, ψ ρ = ∑ k : Fin r, cstarTrace (F k * ρ) • D k :=
  Iff.rfl

/-- Application of $\mathrm{id}_k \otimes \phi$ to a bipartite matrix
$S \in M_k(\mathbb{C}) \otimes M_m(\mathbb{C})$ in `CStarMatrix (Fin k × m) (Fin k × m) ℂ`. -/
def idKronMap (k : ℕ) (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (S : CStarMatrix (Fin k × m) (Fin k × m) ℂ) :
    CStarMatrix (Fin k × n) (Fin k × n) ℂ :=
  CStarMatrix.blockNonUnitalStarAlgEquiv ((CStarMatrix.blockNonUnitalStarAlgEquiv.symm S).map φ)

/-- Definitional formula for `idKronMap`. -/
theorem idKronMap_def (k : ℕ) (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (S : CStarMatrix (Fin k × m) (Fin k × m) ℂ) :
    idKronMap k φ S =
      CStarMatrix.blockNonUnitalStarAlgEquiv
        ((CStarMatrix.blockNonUnitalStarAlgEquiv.symm S).map φ) :=
  by rfl

/-- Entrywise evaluation of `idKronMap`. -/
@[simp, grind =]
theorem idKronMap_apply (k : ℕ) (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (S : CStarMatrix (Fin k × m) (Fin k × m) ℂ) (p q : Fin k × n) :
    idKronMap k φ S p q =
      φ (CStarMatrix.blockNonUnitalStarAlgEquiv.symm S p.1 q.1) p.2 q.2 :=
  by rfl

/-- A linear map $\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is **entanglement breaking** if
$(\mathrm{id}_k \otimes \phi)(S)$ is separable for every $k \in \mathbb{N}$ and every bipartite
quantum state $S \in M_k(\mathbb{C}) \otimes M_m(\mathbb{C})$ (Definition 6.1, line 536). -/
def IsEntanglementBreaking (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ (k : ℕ) (S : CStarMatrix (Fin k × m) (Fin k × m) ℂ),
    IsQuantumState S → IsSeparable (idKronMap k φ S)

/-- Unfolding characterization of `IsEntanglementBreaking`. -/
@[simp, grind =]
theorem isEntanglementBreaking_iff (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsEntanglementBreaking φ ↔
      ∀ (k : ℕ) (S : CStarMatrix (Fin k × m) (Fin k × m) ℂ),
        IsQuantumState S → IsSeparable (idKronMap k φ S) :=
  Iff.rfl

/-- A linear map $\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is
**$(U_A, U_B)$-entanglement breaking** if $(\mathrm{id}_k \otimes \psi)(S)$ is
$(I_k \otimes U_B)$-separable for every $k \in \mathbb{N}$ and every quantum
$(I_k \otimes U_A)$-state $S \in M_k(\mathbb{C}) \otimes M_m(\mathbb{C})$ (Definition 6.2(1),
line 540). -/
def IsUEntanglementBreaking [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ (k : ℕ) (S : CStarMatrix (Fin k × m) (Fin k × m) ℂ),
    IsQuantumUState (unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_A) S →
      IsUSeparable (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_B (idKronMap k ψ S)

/-- Unfolding characterization of `IsUEntanglementBreaking`. -/
@[simp, grind =]
theorem isUEntanglementBreaking_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsUEntanglementBreaking U_A U_B ψ ↔
      ∀ (k : ℕ) (S : CStarMatrix (Fin k × m) (Fin k × m) ℂ),
        IsQuantumUState (unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_A) S →
          IsUSeparable (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_B (idKronMap k ψ S) :=
  Iff.rfl

/-- Untwisting identity for `idKronMap` (Equation `\label{en}`, line 556):
$(\mathrm{id}_k \otimes \mathrm{uUntwist}\,U_A\,U_B\,\psi)(S) =
(I_k \otimes U_B^*) (\mathrm{id}_k \otimes \psi)((I_k \otimes U_A) S)$. -/
theorem idKronMap_uUntwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) (k : ℕ)
    (S : CStarMatrix (Fin k × m) (Fin k × m) ℂ) :
    idKronMap k (uUntwist U_A U_B ψ) S =
      star (unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_B :
        CStarMatrix (Fin k × n) (Fin k × n) ℂ) *
        idKronMap k ψ
          ((unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_A :
            CStarMatrix (Fin k × m) (Fin k × m) ℂ) * S) := by
  have h1 : ∀ (U : unitary (CStarMatrix m m ℂ)) (M : CStarMatrix (Fin k × m) (Fin k × m) ℂ),
      CStarMatrix.blockNonUnitalStarAlgEquiv.symm
        ((unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U :
          CStarMatrix (Fin k × m) (Fin k × m) ℂ) * M) =
      diagUnitary (k := Fin k) U * CStarMatrix.blockNonUnitalStarAlgEquiv.symm M := by
    intro U M
    ext a b i j
    rw [CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply, diagUnitary_mul_apply]
    simp only [CStarMatrix.mul_apply, Fintype.sum_prod_type, coe_unitaryKron, kronCStar_apply,
      OneMemClass.coe_one, CStarMatrix.one_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca
      refine Finset.sum_eq_zero fun r _ ↦ by simp [hca.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have h2 : ∀ (U : unitary (CStarMatrix n n ℂ))
      (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)),
      CStarMatrix.blockNonUnitalStarAlgEquiv (star (diagUnitary (k := Fin k) U) * M) =
      star (unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U :
        CStarMatrix (Fin k × n) (Fin k × n) ℂ) * CStarMatrix.blockNonUnitalStarAlgEquiv M := by
    intro U M
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, star_diagUnitary_mul_apply]
    simp only [CStarMatrix.mul_apply, Fintype.sum_prod_type, coe_unitaryKron, star_kronCStar,
      kronCStar_apply, OneMemClass.coe_one, star_one, CStarMatrix.one_apply,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
    symm
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca
      refine Finset.sum_eq_zero fun r _ ↦ by simp [hca.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [idKronMap_def, idKronMap_def, h1 U_A S, ← h2 U_B]
  congr 1
  ext a b i j
  simp [CStarMatrix.map_apply, star_diagUnitary_mul_apply, diagUnitary_mul_apply, uUntwist_apply]

/-! ### Horodecki–Shor–Ruskai Theorem 4 and Theorem 6.3 (`\label{thrm}`) -/

/-- **Horodecki–Shor–Ruskai Equivalence**: a quantum channel
$\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is entanglement breaking if and only if $\phi$ admits
a Holevo form $\phi(\rho) = \sum_k \mathrm{Tr}(E_k \rho) R_k$ (proved in full under standard
Lean axioms). -/
theorem isEntanglementBreaking_iff_isHolevoForm [DecidableEq m]
    {φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ} (hφ : IsQuantumChannel φ) :
    IsEntanglementBreaking φ ↔ IsHolevoForm φ := by
  have hφ_tp : IsTracePreserving φ := ((isQuantumChannel_iff φ).mp hφ).2
  rcases isEmpty_or_nonempty m with hm | hm
  · constructor
    · intro _
      refine ⟨0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0,
        ⟨fun k ↦ k.elim0, ?_⟩, fun ρ ↦ ?_⟩
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        ext i; exact (hm.false i).elim
      · have hρ : ρ = 0 := by ext i; exact (hm.false i).elim
        simp [hρ]
    · intro _ k S hS
      have htr : cstarTrace S = 1 := ((isQuantumState_iff S).mp hS).2
      have htr0 : cstarTrace S = 0 := by
        rw [cstarTrace_def]
        exact Finset.sum_eq_zero fun p _ ↦ (hm.false p.2).elim
      exact absurd (htr0.symm.trans htr) zero_ne_one
  constructor
  · intro heb
    let e := Fintype.equivFin m
    let d : ℕ := Fintype.card m
    have hd_pos : 0 < d := Fintype.card_pos_iff.mpr hm
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    let Ωblock : CStarMatrix (Fin d) (Fin d) (CStarMatrix m m ℂ) :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ CStarMatrix.stdBasis (e.symm i) (e.symm j))
    have hΩblock_nonneg : 0 ≤ Ωblock := by
      have hre : Ωblock = CStarMatrix.reindexₐ ℂ (CStarMatrix m m ℂ) e
          (CStarMatrix.universalChoi m) := by
        ext i j a b; rfl
      rw [hre]
      exact map_nonneg (CStarMatrix.reindexₐ ℂ (CStarMatrix m m ℂ) e)
        CStarMatrix.universalChoi_nonneg
    let S : CStarMatrix (Fin d × m) (Fin d × m) ℂ :=
      ((1 : ℂ) / d) • CStarMatrix.blockNonUnitalStarAlgEquiv Ωblock
    have hS_nonneg : 0 ≤ S := by
      refine smul_nonneg ?_
        ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff Ωblock).mpr hΩblock_nonneg)
      have hreal : ((1 : ℂ) / d) = ((1 / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal]
      exact ofReal_nonneg_of_nonneg (by positivity)
    have hS_trace : cstarTrace S = 1 := by
      rw [cstarTrace_smul, cstarTrace_def, Fintype.sum_prod_type]
      have hsum :
          ∑ i : Fin d, ∑ a : m,
              (CStarMatrix.blockNonUnitalStarAlgEquiv Ωblock) (i, a) (i, a) =
            (d : ℂ) := by
        have hinner : ∀ i : Fin d,
            ∑ a : m, (CStarMatrix.blockNonUnitalStarAlgEquiv Ωblock) (i, a) (i, a) =
              1 := fun i ↦ by
          change ∑ a : m, CStarMatrix.stdBasis (e.symm i) (e.symm i) a a = 1
          rw [Finset.sum_eq_single (e.symm i)]
          · simp
          · intro a _ ha; simp [ha.symm]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        simp_rw [hinner]
        simp
      rw [hsum]
      field_simp [hd_ne]
    obtain ⟨r, p, A, B, hp, _, hA, hB, hsep⟩ :=
      (isSeparable_iff _).mp (heb d S ((isQuantumState_iff S).mpr ⟨hS_nonneg, hS_trace⟩))
    have hS_map : idKronMap d φ S =
        ((1 : ℂ) / d) • CStarMatrix.blockNonUnitalStarAlgEquiv (Ωblock.map φ) := by
      ext ⟨i, α⟩ ⟨j, β⟩
      have hsymm : CStarMatrix.blockNonUnitalStarAlgEquiv.symm S = ((1 : ℂ) / d) • Ωblock := by
        ext i' j' a' b'; rfl
      rw [idKronMap_def, CStarMatrix.blockNonUnitalStarAlgEquiv_apply, hsymm]
      simp only [CStarMatrix.map_apply, CStarMatrix.smul_apply, map_smul,
        CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
    let active : Finset (Fin r) := Finset.univ.filter fun k ↦ cstarTrace (B k) ≠ 0
    let mcard : ℕ := active.card
    let ea := active.equivFin
    let R : Fin mcard → CStarMatrix n n ℂ := fun idx ↦
      (cstarTrace (B (ea.symm idx).1))⁻¹ • B (ea.symm idx).1
    let E : Fin mcard → CStarMatrix m m ℂ := fun idx ↦
      let k := (ea.symm idx).1
      ((d : ℂ) * (p k : ℂ) * cstarTrace (B k)) •
        CStarMatrix.ofMatrix (Matrix.of fun a b : m ↦ A k (e b) (e a))
    have hR_state : ∀ idx : Fin mcard, IsQuantumState (R idx) := fun idx ↦ by
      have hne : cstarTrace (B (ea.symm idx).1) ≠ 0 :=
        (Finset.mem_filter.mp (ea.symm idx).2).2
      have htr_nonneg : 0 ≤ cstarTrace (B (ea.symm idx).1) :=
        cstarTrace_nonneg (hB (ea.symm idx).1)
      have hre_pos : 0 < (cstarTrace (B (ea.symm idx).1)).re := by
        rcases (Complex.nonneg_iff.mp htr_nonneg) with ⟨hre, him⟩
        rcases lt_or_eq_of_le hre with hpos | hzero
        · exact hpos
        · exfalso; apply hne; exact Complex.ext hzero.symm him.symm
      have hinv_nonneg : 0 ≤ (cstarTrace (B (ea.symm idx).1))⁻¹ := by
        rcases (Complex.nonneg_iff.mp htr_nonneg) with ⟨_, him⟩
        have hcoe : cstarTrace (B (ea.symm idx).1) = ((cstarTrace (B (ea.symm idx).1)).re : ℂ) :=
          Complex.ext rfl (by simpa using him.symm)
        rw [hcoe, ← Complex.ofReal_inv]
        exact ofReal_nonneg_of_nonneg (inv_nonneg.mpr hre_pos.le)
      rw [isQuantumState_iff]
      refine ⟨smul_nonneg hinv_nonneg (hB _), ?_⟩
      dsimp only [R]
      rw [cstarTrace_smul, inv_mul_cancel₀ hne]
    have hE_nonneg : ∀ idx : Fin mcard, 0 ≤ E idx := fun idx ↦ by
      let k := (ea.symm idx).1
      have hcoef : 0 ≤ (d : ℂ) * (p k : ℂ) * cstarTrace (B k) := by
        have h1 : (0 : ℂ) ≤ (d : ℂ) := by exact_mod_cast hd_pos.le
        have h2 : (0 : ℂ) ≤ (p k : ℂ) := ofReal_nonneg_of_nonneg (hp k)
        exact mul_nonneg (mul_nonneg h1 h2) (cstarTrace_nonneg (hB k))
      have hA_re : 0 ≤ CStarMatrix.ofMatrix (Matrix.of fun a b : m ↦ A k (e b) (e a)) := by
        let M : CStarMatrix m m ℂ :=
          CStarMatrix.ofMatrix (Matrix.of fun a b : m ↦ A k (e a) (e b))
        have hM_nonneg : 0 ≤ M := by
          rw [CStarMatrix.nonneg_iff_posSemidef]
          exact (CStarMatrix.nonneg_iff_posSemidef.mp (hA k)).submatrix e
        have htrans : CStarMatrix.ofMatrix (Matrix.of fun a b : m ↦ A k (e b) (e a)) =
            M.transpose := by
          ext a b; rfl
        rw [htrans, CStarMatrix.transpose_nonneg_iff]
        exact hM_nonneg
      exact smul_nonneg hcoef hA_re
    have hHolevo :
        ∀ ρ : CStarMatrix m m ℂ, φ ρ = ∑ idx : Fin mcard, cstarTrace (E idx * ρ) • R idx := by
      have hbasis : ∀ a b : m,
          φ (CStarMatrix.stdBasis a b) =
            ∑ idx : Fin mcard, cstarTrace (E idx * CStarMatrix.stdBasis a b) • R idx := by
        intro a b
        have hblk : φ (CStarMatrix.stdBasis a b) =
            ∑ k : Fin r, ((d : ℂ) * (p k : ℂ) * A k (e a) (e b)) • B k := by
          ext α β
          have hentry := congrArg (fun M : CStarMatrix (Fin d × n) (Fin d × n) ℂ ↦
            M (e a, α) (e b, β)) (hS_map.symm.trans hsep)
          simp only [CStarMatrix.smul_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
            CStarMatrix.map_apply, Ωblock, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
            Equiv.symm_apply_apply, CStarMatrix.sum_apply, kronCStar_apply, smul_eq_mul] at hentry
          have hmul := congrArg (fun z : ℂ ↦ (d : ℂ) * z) hentry
          rw [← mul_assoc, mul_one_div_cancel hd_ne, one_mul, Finset.mul_sum] at hmul
          rw [hmul, CStarMatrix.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [smul_eq_mul, mul_assoc]
        rw [hblk]
        have hdrop : ∑ k : Fin r, ((d : ℂ) * (p k : ℂ) * A k (e a) (e b)) • B k =
            ∑ k ∈ active, ((d : ℂ) * (p k : ℂ) * A k (e a) (e b)) • B k := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
          have htr0 : cstarTrace (B k) = 0 := by
            by_contra hne
            exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          rw [eq_zero_of_nonneg_of_cstarTrace_eq_zero (hB k) htr0, smul_zero]
        rw [hdrop, ← Finset.sum_coe_sort active, ← Equiv.sum_comp ea.symm]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hne : cstarTrace (B (ea.symm idx).1) ≠ 0 :=
          (Finset.mem_filter.mp (ea.symm idx).2).2
        rw [cstarTrace_mul_stdBasis]
        simp only [E, R, CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          smul_eq_mul, smul_smul]
        congr 1
        field_simp [hne]
      intro ρ
      calc
        φ ρ = φ (∑ a : m, ∑ b : m, ρ a b • CStarMatrix.stdBasis a b) := by
          rw [← CStarMatrix.matrix_eq_sum_stdBasis ρ]
        _ = ∑ a : m, ∑ b : m, ∑ idx : Fin mcard,
              (ρ a b * cstarTrace (E idx * CStarMatrix.stdBasis a b)) • R idx := by
          simp only [map_sum, map_smul, hbasis, Finset.smul_sum, smul_smul]
        _ = ∑ idx : Fin mcard,
              (∑ a : m, ∑ b : m,
                ρ a b * cstarTrace (E idx * CStarMatrix.stdBasis a b)) • R idx := by
          rw [Finset.sum_comm]
          have hswap : ∀ b : m,
              (∑ a : m, ∑ idx : Fin mcard,
                  (ρ a b * cstarTrace (E idx * CStarMatrix.stdBasis a b)) • R idx) =
                ∑ idx : Fin mcard, ∑ a : m,
                  (ρ a b * cstarTrace (E idx * CStarMatrix.stdBasis a b)) • R idx := fun _ ↦
            Finset.sum_comm
          simp_rw [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [Finset.sum_smul]
        _ = ∑ idx : Fin mcard, cstarTrace (E idx * ρ) • R idx := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          congr 1
          conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis ρ]
          simp only [Finset.mul_sum, mul_smul_comm, cstarTrace_sum, cstarTrace_smul]
    have hE_sum : ∑ idx : Fin mcard, E idx = 1 := by
      apply sub_eq_zero.mp
      apply eq_zero_of_forall_cstarTrace_mul_eq_zero
      intro ρ
      have h1 : cstarTrace ((∑ idx : Fin mcard, E idx) * ρ) = cstarTrace (φ ρ) := by
        rw [hHolevo ρ, cstarTrace_sum, Finset.sum_mul, cstarTrace_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hRtr : cstarTrace (R idx) = 1 := ((isQuantumState_iff (R idx)).mp (hR_state idx)).2
        rw [cstarTrace_smul, hRtr, mul_one]
      have hsub : cstarTrace (((∑ idx : Fin mcard, E idx) - 1) * ρ) =
          cstarTrace ((∑ idx : Fin mcard, E idx) * ρ) - cstarTrace ρ := by
        rw [sub_mul, one_mul]
        simp [cstarTrace_def, Finset.sum_sub_distrib]
      rw [hsub, h1, (isTracePreserving_iff φ).mp hφ_tp ρ, sub_self]
    exact ⟨mcard, R, E, hR_state, ⟨hE_nonneg, hE_sum⟩, hHolevo⟩
  · rintro ⟨r, R, E, hR, ⟨hE_nonneg, hE_sum⟩, hHolevo⟩
    intro k S hS
    obtain ⟨hS_nonneg, _⟩ := (isQuantumState_iff S).mp hS
    let A : Fin r → CStarMatrix (Fin k) (Fin k) ℂ := fun j ↦
      CStarMatrix.ofMatrix (Matrix.of fun a b ↦
        cstarTrace (E j * (CStarMatrix.blockNonUnitalStarAlgEquiv.symm S) a b))
    have hA_nonneg : ∀ j : Fin r, 0 ≤ A j := fun j ↦ by
      obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hE_nonneg j)
      obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS_nonneg
      let u : Fin k × m → m → Fin k → ℂ := fun t r₁ a ↦
        ∑ x : m, Q r₁ x * star (W t (a, x))
      have hA_eq : A j =
          ∑ t : Fin k × m, ∑ r₁ : m,
            CStarMatrix.ofMatrix (Matrix.vecMulVec (u t r₁) (star (u t r₁))) := by
        ext a b
        have hW_entry : ∀ x y : m, S (a, x) (b, y) =
            ∑ t : Fin k × m, star (W t (a, x)) * W t (b, y) := fun x y ↦ by
          have := congrArg (fun M : CStarMatrix (Fin k × m) (Fin k × m) ℂ ↦ M (a, x) (b, y)) hW
          simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using this
        have hLHS :
            A j a b =
              ∑ i : m, ∑ x : m, ∑ r₁ : m, ∑ t : Fin k × m,
                Q r₁ x * star (W t (a, x)) * (star (Q r₁ i) * W t (b, i)) := by
          simp only [A, CStarMatrix.ofMatrix_apply, Matrix.of_apply, hQ, cstarTrace_def,
            CStarMatrix.mul_apply, CStarMatrix.star_apply,
            CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply]
          simp_rw [hW_entry, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          ring
        have hRHS :
            (∑ t : Fin k × m, ∑ r₁ : m,
                CStarMatrix.ofMatrix (Matrix.vecMulVec (u t r₁) (star (u t r₁)))) a b =
              ∑ t : Fin k × m, ∑ r₁ : m, ∑ x : m, ∑ i : m,
                Q r₁ x * star (W t (a, x)) * (star (Q r₁ i) * W t (b, i)) := by
          simp only [CStarMatrix.sum_apply, CStarMatrix.ofMatrix_apply, Matrix.vecMulVec_apply,
            Pi.star_apply]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
          have hstar_u : star (u t r₁ b) = ∑ i : m, star (Q r₁ i) * W t (b, i) := by
            simp only [u, star_sum, star_mul, star_star]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          rw [hstar_u, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
        rw [hLHS, hRHS]
        let g : m → m → m → Fin k × m → ℂ := fun i x r₁ t ↦
          Q r₁ x * star (W t (a, x)) * (star (Q r₁ i) * W t (b, i))
        let e₄ : m × m × m × (Fin k × m) ≃ (Fin k × m) × m × m × m :=
          { toFun := fun p ↦ (p.2.2.2, p.2.2.1, p.2.1, p.1)
            invFun := fun q ↦ (q.2.2.2, q.2.2.1, q.2.1, q.1)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hsum1 :
            ∑ p : m × m × m × (Fin k × m), g p.1 p.2.1 p.2.2.1 p.2.2.2 =
              ∑ i : m, ∑ x : m, ∑ r₁ : m, ∑ t : Fin k × m, g i x r₁ t := by
          simp only [Fintype.sum_prod_type]
        have hsum2 :
            ∑ q : (Fin k × m) × m × m × m, g q.2.2.2 q.2.2.1 q.2.1 q.1 =
              ∑ t : Fin k × m, ∑ r₁ : m, ∑ x : m, ∑ i : m, g i x r₁ t := by
          simp only [Fintype.sum_prod_type]
        rw [← hsum1, ← hsum2]
        exact (Equiv.sum_comp e₄.symm fun p ↦ g p.1 p.2.1 p.2.2.1 p.2.2.2).symm
      rw [hA_eq]
      refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun r₁ _ ↦ ?_
      exact CStarMatrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star (u t r₁))
    have hmap_eq : idKronMap k φ S = ∑ j : Fin r, kronCStar (A j) (R j) := by
      ext ⟨a, α⟩ ⟨b, β⟩
      rw [idKronMap_def, CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
        hHolevo, CStarMatrix.sum_apply, CStarMatrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [CStarMatrix.smul_apply, smul_eq_mul, kronCStar_apply]
      rfl
    by_cases hr0 : r = 0
    · exfalso
      subst hr0
      obtain ⟨m₀⟩ := hm
      have h1 := hE_sum
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
      have h01 : (0 : CStarMatrix m m ℂ) m₀ m₀ = (1 : CStarMatrix m m ℂ) m₀ m₀ :=
        congrArg (fun M ↦ M m₀ m₀) h1
      simp at h01
    · rw [hmap_eq]
      exact isSeparable_of_sum_nonneg (Nat.pos_of_ne_zero hr0) A R hA_nonneg fun j ↦
        ((isQuantumState_iff (R j)).mp (hR j)).1

/-- A quantum $(U_A, U_B)$-channel $\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is
$(U_A, U_B)$-entanglement breaking if and only if $\phi = \mathrm{uUntwist}\,U_A\,U_B\,\psi$
is entanglement breaking. -/
theorem isUEntanglementBreaking_iff_isEntanglementBreaking_uUntwist
    [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsUEntanglementBreaking U_A U_B ψ ↔ IsEntanglementBreaking (uUntwist U_A U_B ψ) := by
  constructor
  · intro h k S hS
    have hUS : IsQuantumUState (unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_A)
        ((unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_A :
          CStarMatrix (Fin k × m) (Fin k × m) ℂ) * S) :=
      (isQuantumUState_unitary_mul_iff _ S).mpr hS
    have husep := h k _ hUS
    rw [isUSeparable_iff_isSeparable_mul, ← idKronMap_uUntwist] at husep
    exact husep
  · intro h k S hUS
    have hS : IsQuantumState
        (star (unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_A :
          CStarMatrix (Fin k × m) (Fin k × m) ℂ) * S) :=
      (isQuantumUState_iff _ S).mp hUS
    have hsep := h k _ hS
    have hS' :
        (unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_A :
            CStarMatrix (Fin k × m) (Fin k × m) ℂ) *
          (star (unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_A :
            CStarMatrix (Fin k × m) (Fin k × m) ℂ) * S) = S := by
      rw [← mul_assoc, Unitary.mul_star_self_of_mem
        (unitaryKron (1 : unitary (CStarMatrix (Fin k) (Fin k) ℂ)) U_A).2, one_mul]
    rw [idKronMap_uUntwist, hS', ← isUSeparable_iff_isSeparable_mul] at hsep
    exact hsep

/-- $\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is in $(U_A, U_B)$-Holevo form if and only if
$\phi = \mathrm{uUntwist}\,U_A\,U_B\,\psi$ is in Holevo form. -/
theorem isUHolevoForm_iff_isHolevoForm_uUntwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsUHolevoForm U_A U_B ψ ↔ IsHolevoForm (uUntwist U_A U_B ψ) := by
  constructor
  · rintro ⟨r, D, F, hD, ⟨hFpos, hFsum⟩, hψ⟩
    refine ⟨r, fun k ↦ star (U_B : CStarMatrix n n ℂ) * D k,
      fun k ↦ F k * (U_A : CStarMatrix m m ℂ), fun k ↦ (isQuantumUState_iff U_B (D k)).mp (hD k),
      ⟨hFpos, hFsum⟩, fun ρ ↦ ?_⟩
    rw [uUntwist_apply, hψ ((U_A : CStarMatrix m m ℂ) * ρ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm]
    congr 1
    rw [mul_assoc]
  · rintro ⟨r, R, E, hR, ⟨hEpos, hEsum⟩, hφ⟩
    refine ⟨r, fun k ↦ (U_B : CStarMatrix n n ℂ) * R k,
      fun k ↦ E k * star (U_A : CStarMatrix m m ℂ),
      fun k ↦ (isQuantumUState_unitary_mul_iff U_B (R k)).mpr (hR k),
      ⟨fun k ↦ by
          rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
          exact hEpos k,
        by
          simp_rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
          exact hEsum⟩,
      fun ρ ↦ ?_⟩
    have htwist : ψ ρ = uTwist U_A U_B (uUntwist U_A U_B ψ) ρ := by rw [uTwist_uUntwist]
    rw [htwist, uTwist_apply, hφ (star (U_A : CStarMatrix m m ℂ) * ρ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm]
    congr 1
    rw [mul_assoc]

/-- **Theorem 6.3 (`\label{thrm}`, lines 548–570)**: a quantum $(U_A, U_B)$-channel
$\psi : M_A \to M_B$ is $(U_A, U_B)$-entanglement breaking if and only if $\psi$ is in
$(U_A, U_B)$-Holevo form. -/
theorem isUEntanglementBreaking_iff_isUHolevoForm [DecidableEq m] [DecidableEq n]
    {U_A : unitary (CStarMatrix m m ℂ)} {U_B : unitary (CStarMatrix n n ℂ)}
    {ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ} (hψ : IsQuantumUChannel U_A U_B ψ) :
    IsUEntanglementBreaking U_A U_B ψ ↔ IsUHolevoForm U_A U_B ψ := by
  have hφ : IsQuantumChannel (uUntwist U_A U_B ψ) :=
    (isQuantumUChannel_iff_isQuantumChannel_uUntwist U_A U_B ψ).mp hψ
  rw [isUEntanglementBreaking_iff_isEntanglementBreaking_uUntwist,
    isUHolevoForm_iff_isHolevoForm_uUntwist]
  exact isEntanglementBreaking_iff_isHolevoForm hφ

/-! ### Remark 6.4 (lines 571–573) -/

/-- A linear map $\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is **positive** if $0 \le V$
implies $0 \le \phi(V)$ for all $V \in M_m(\mathbb{C})$. -/
def IsPositive (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ V : CStarMatrix m m ℂ, 0 ≤ V → 0 ≤ φ V

/-- Unfolding characterization of `IsPositive`. -/
@[simp, grind =]
theorem isPositive_iff (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsPositive φ ↔ ∀ V : CStarMatrix m m ℂ, 0 ≤ V → 0 ≤ φ V :=
  Iff.rfl

/-- A linear map $\psi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is **$(U_A, U_B)$-positive** if
it maps $U_A$-positive matrices into $U_B$-positive matrices. -/
def IsU1U2Positive [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : Prop :=
  ∀ V : CStarMatrix m m ℂ, IsUPositive U_A V → IsUPositive U_B (ψ V)

/-- Unfolding characterization of `IsU1U2Positive`. -/
@[simp, grind =]
theorem isU1U2Positive_iff [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (ψ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsU1U2Positive U_A U_B ψ ↔ ∀ V, IsUPositive U_A V → IsUPositive U_B (ψ V) :=
  Iff.rfl

/-- **Remark 6.4** (line 572): a linear map $\phi : M_m(\mathbb{C}) \to M_n(\mathbb{C})$ is
positive if and only if $\psi = \mathrm{uTwist}\,U_A\,U_B\,\phi$ is $(U_A, U_B)$-positive. -/
theorem isPositive_iff_isU1U2Positive_uTwist [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsPositive φ ↔ IsU1U2Positive U_A U_B (uTwist U_A U_B φ) := by
  rw [isPositive_iff, isU1U2Positive_iff]
  constructor
  · intro hφ V hV
    rw [isUPositive_iff, uTwist_apply, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    rw [isUPositive_iff] at hV
    exact hφ (star (U_A : CStarMatrix m m ℂ) * V) hV
  · intro hψ V hV
    have hUV : IsUPositive U_A ((U_A : CStarMatrix m m ℂ) * V) := by
      rw [isUPositive_iff, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
      exact hV
    have hmap := hψ ((U_A : CStarMatrix m m ℂ) * V) hUV
    rw [isUPositive_iff, uTwist_apply, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
      ← mul_assoc, Unitary.coe_star_mul_self, one_mul] at hmap
    exact hmap

/-- Composition compatibility of $U$-twisting: for $\psi = \mathrm{uTwist}\,U_A\,U_B\,\phi$ and
$\omega = \mathrm{uTwist}\,U_B\,U_C\,\theta$, $\theta \circ \phi$ is completely positive if and
only if $\omega \circ \psi$ is $(U_A, U_C)$-CP (Remark 6.4, lines 572–573). -/
theorem comp_isCompletelyPositive_iff_uTwist_comp_isCompletelyUPositive
    {p : Type*} [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (U_C : unitary (CStarMatrix p p ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (θ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix p p ℂ) :
    IsCompletelyPositive (θ.comp φ) ↔
      IsCompletelyUPositive U_A U_C ((uTwist U_B U_C θ).comp (uTwist U_A U_B φ)) := by
  have hcomp : (uTwist U_B U_C θ).comp (uTwist U_A U_B φ) = uTwist U_A U_C (θ.comp φ) := by
    ext X i j
    simp only [LinearMap.comp_apply, uTwist_apply, ← mul_assoc, Unitary.coe_star_mul_self,
      one_mul]
  rw [hcomp]
  exact isCompletelyPositive_iff_isCompletelyUPositive_uTwist U_A U_C (θ.comp φ)

/-- **Remark 6.4** (lines 572–573): for $\psi = \mathrm{uTwist}\,U_A\,U_B\,\phi$,
$\theta \circ \phi$ is CP for every CP map $\theta : M_B \to M_C$ if and only if
$\omega \circ \psi$ is $(U_A, U_C)$-CP for every $(U_B, U_C)$-CP map
$\omega : M_B \to M_C$. -/
theorem forall_comp_isCompletelyPositive_iff_forall_comp_isCompletelyUPositive
    {p : Type*} [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (U_C : unitary (CStarMatrix p p ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    (∀ θ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix p p ℂ,
      IsCompletelyPositive θ → IsCompletelyPositive (θ.comp φ)) ↔
    (∀ ω : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix p p ℂ,
      IsCompletelyUPositive U_B U_C ω →
        IsCompletelyUPositive U_A U_C (ω.comp (uTwist U_A U_B φ))) := by
  constructor
  · intro h ω hω
    have hθ : IsCompletelyPositive (uUntwist U_B U_C ω) :=
      (isCompletelyUPositive_iff_isCompletelyPositive_uUntwist U_B U_C ω).mp hω
    have hcomp := (comp_isCompletelyPositive_iff_uTwist_comp_isCompletelyUPositive
      U_A U_B U_C φ (uUntwist U_B U_C ω)).mp (h _ hθ)
    rwa [uTwist_uUntwist] at hcomp
  · intro h θ hθ
    have hω : IsCompletelyUPositive U_B U_C (uTwist U_B U_C θ) :=
      (isCompletelyPositive_iff_isCompletelyUPositive_uTwist U_B U_C θ).mp hθ
    exact (comp_isCompletelyPositive_iff_uTwist_comp_isCompletelyUPositive
      U_A U_B U_C φ θ).mpr (h _ hω)

/-- **Remark 6.4** (lines 572–573): a linear map $\phi$ is entanglement breaking if and only if
$\psi = \mathrm{uTwist}\,U_A\,U_B\,\phi$ is $(U_A, U_B)$-entanglement breaking. -/
theorem isEntanglementBreaking_iff_isUEntanglementBreaking_uTwist
    [DecidableEq m] [DecidableEq n]
    (U_A : unitary (CStarMatrix m m ℂ)) (U_B : unitary (CStarMatrix n n ℂ))
    (φ : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsEntanglementBreaking φ ↔ IsUEntanglementBreaking U_A U_B (uTwist U_A U_B φ) := by
  have h := isUEntanglementBreaking_iff_isEntanglementBreaking_uUntwist U_A U_B
    (uTwist U_A U_B φ)
  rw [uUntwist_uTwist] at h
  exact h.symm

end EntanglementBreaking

end Mat

end Papers.arxiv_2404_18160
