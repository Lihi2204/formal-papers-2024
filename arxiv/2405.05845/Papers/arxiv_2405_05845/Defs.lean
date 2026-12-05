module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Non-Binary Covering Codes for Low-Access Computations", arXiv:2405.05845 (v1),
   https://arxiv.org/abs/2405.05845v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-!
# Quantized Linear Computations, Systematic Protocols, and Feasibility

This module formalizes the distributed storage and low-access computation model of Section II-A of
Vinayak Ramkumar, Netanel Raviv, and Itzhak Tamo, *"Non-Binary Covering Codes for Low-Access
Computations"*, `arXiv:2405.05845v1`:

1. Quantized linear queries (`linearQuery`, `quantizedLinearFamily`), systematic linear encoding
   matrices (`IsSystematicMatrix`), and node-access recovery (`CanRecoverWithinAccess`), together
   with equivalence to arbitrary nonlinear combiners (`CanRecoverByCombiner`,
   `canRecoverWithinAccess_iff_canRecoverByCombiner`).
2. `Protocol`, block replication (`Protocol.replicate`), and block direct sum (`Protocol.sum`).
3. Asymptotic feasibility (`IsFeasiblePair`), fundamental parameter bounds (`1 ≤ α`, `0 ≤ β`),
   feasibility from a single positive-dimension protocol (`isFeasiblePair_of_protocol`),
   convexity of feasible pairs (`IsFeasiblePair.convexCombo`, `convex_setOf_isFeasiblePair`), and
   universal encoding families (`IsUniversalEncodingSeq`).

## Main declarations
* `Papers.arxiv_2405_05845.linearQuery`, `Papers.arxiv_2405_05845.quantizedLinearFamily`
* `Papers.arxiv_2405_05845.IsSystematicMatrix`,
  `Papers.arxiv_2405_05845.le_of_isSystematicMatrix`
* `Papers.arxiv_2405_05845.CanRecoverWithinAccess`,
  `Papers.arxiv_2405_05845.CanRecoverByCombiner`,
  `Papers.arxiv_2405_05845.canRecoverWithinAccess_iff_canRecoverByCombiner`
* `Papers.arxiv_2405_05845.Protocol`, `Papers.arxiv_2405_05845.Protocol.replicate`,
  `Papers.arxiv_2405_05845.Protocol.sum`
* `Papers.arxiv_2405_05845.IsFeasiblePair`,
  `Papers.arxiv_2405_05845.isFeasiblePair_of_protocol`,
  `Papers.arxiv_2405_05845.IsFeasiblePair.convexCombo`,
  `Papers.arxiv_2405_05845.convex_setOf_isFeasiblePair`,
  `Papers.arxiv_2405_05845.IsUniversalEncodingSeq`

## Source correspondence
* `arXiv.tex` (`arXiv:2405.05845v1`):
  * Section II-A (`\label{sec:background}`, lines 431–447): `linearQuery`,
    `quantizedLinearFamily`, `IsSystematicMatrix`, `CanRecoverWithinAccess`,
    `CanRecoverByCombiner`, `Protocol`, `IsFeasiblePair`, `IsUniversalEncodingSeq`.
  * Section IV convexity remark (line 740): `Protocol.sum`, `IsFeasiblePair.convexCombo`,
    `convex_setOf_isFeasiblePair`.

## Formalization Notes
None.
-/

public section

open Filter Finset Function Matrix Set Topology

namespace Papers.arxiv_2405_05845

/-! ### Queries, Systematic Encoding, and Combiner Equivalence -/

section QueriesAndSystematic

/-- The linear query $f_w(x) = w x^{\mathsf{T}} = w \cdot x$ on $\mathbb{R}^k$ associated with a
coefficient vector $w \in \mathbb{R}^k$. -/
def linearQuery {k : ℕ} (w x : Fin k → ℝ) : ℝ := w ⬝ᵥ x

/-- Definitional expansion of `linearQuery`. -/
theorem linearQuery_def {k : ℕ} (w x : Fin k → ℝ) : linearQuery w x = w ⬝ᵥ x := by rfl

@[simp, grind =]
theorem linearQuery_apply {k : ℕ} (w x : Fin k → ℝ) : linearQuery w x = w ⬝ᵥ x := by rfl

/-- The quantized linear computation family
$\mathcal{F}_{\mathcal{A}} = \{f(x) = w x^{\mathsf{T}} \mid w \in \mathcal{A}^k\}$ of dimension $k$
with coefficients restricted to $A \subseteq \mathbb{R}$. -/
def quantizedLinearFamily (A : Set ℝ) (k : ℕ) : Set ((Fin k → ℝ) → ℝ) :=
  {f | ∃ w : Fin k → ℝ, (∀ i, w i ∈ A) ∧ f = fun x ↦ w ⬝ᵥ x}

/-- Definitional expansion of `quantizedLinearFamily`. -/
theorem quantizedLinearFamily_def (A : Set ℝ) (k : ℕ) :
    quantizedLinearFamily A k =
      {f | ∃ w : Fin k → ℝ, (∀ i, w i ∈ A) ∧ f = fun x ↦ w ⬝ᵥ x} := by rfl

@[simp, grind =]
theorem mem_quantizedLinearFamily {A : Set ℝ} {k : ℕ} {f : (Fin k → ℝ) → ℝ} :
    f ∈ quantizedLinearFamily A k ↔
      ∃ w : Fin k → ℝ, (∀ i, w i ∈ A) ∧ f = fun x ↦ w ⬝ᵥ x := by rfl

/-- An encoding matrix $M \in \mathbb{R}^{k \times n}$ is systematic if for every data coordinate
$i \in \mathrm{Fin}\ k$ there is a storage node $j \in \mathrm{Fin}\ n$ storing the uncoded
coordinate $(x M)_j = x_i$ for all $x \in \mathbb{R}^k$. -/
def IsSystematicMatrix {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  ∀ i : Fin k, ∃ j : Fin n, ∀ x : Fin k → ℝ, (x ᵥ* M) j = x i

/-- Definitional expansion of `IsSystematicMatrix`. -/
theorem isSystematicMatrix_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) :
    IsSystematicMatrix M =
      (∀ i : Fin k, ∃ j : Fin n, ∀ x : Fin k → ℝ, (x ᵥ* M) j = x i) := by rfl

@[simp, grind =]
theorem isSystematicMatrix_iff {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ} :
    IsSystematicMatrix M ↔ ∀ i : Fin k, ∃ j : Fin n, ∀ x : Fin k → ℝ, (x ᵥ* M) j = x i := by rfl

/-- Node $j$ of the linear encoding $x \mapsto x M$ stores the $i$-th data coordinate $x_i$ for all
$x \in \mathbb{R}^k$ if and only if column $j$ of $M$ is the standard basis vector $e_i$. -/
theorem forall_vecMul_eq_iff_col_eq_single {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (i : Fin k) (j : Fin n) :
    (∀ x : Fin k → ℝ, (x ᵥ* M) j = x i) ↔ (fun r ↦ M r j) = Pi.single i 1 := by
  constructor
  · intro h
    ext r
    simpa [vecMul, dotProduct, Pi.single_apply, eq_comm] using h (Pi.single r 1)
  · intro h x
    have hcol : ∀ r : Fin k, M r j = (Pi.single i (1 : ℝ) : Fin k → ℝ) r := congrFun h
    simp [vecMul, dotProduct, hcol, Pi.single_apply]

/-- Column-basis characterization of `IsSystematicMatrix`: every standard basis vector $e_i$
($i \in \mathrm{Fin}\ k$) appears as a column of $M$. -/
theorem isSystematicMatrix_iff_exists_col_eq_single {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ} :
    IsSystematicMatrix M ↔ ∀ i : Fin k, ∃ j : Fin n, (fun r ↦ M r j) = Pi.single i 1 := by
  simp_rw [isSystematicMatrix_iff, forall_vecMul_eq_iff_col_eq_single]

/-- Every systematic encoding matrix $M \in \mathbb{R}^{k \times n}$ satisfies $k \le n$. -/
theorem le_of_isSystematicMatrix {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ}
    (hM : IsSystematicMatrix M) : k ≤ n := by
  choose f hf using (isSystematicMatrix_iff.mp hM)
  have hinj : Function.Injective f := by
    intro i₁ i₂ hfeq
    have h₁ := hf i₁ (Pi.single i₁ 1)
    have h₂ := hf i₂ (Pi.single i₁ 1)
    rw [hfeq] at h₁
    have heq : (Pi.single i₁ (1 : ℝ) : Fin k → ℝ) i₁ = (Pi.single i₁ (1 : ℝ) : Fin k → ℝ) i₂ :=
      h₁.symm.trans h₂
    by_contra hne
    simp [hne] at heq
  simpa using Fintype.card_le_of_injective f hinj

/-- A linear query $w x^{\mathsf{T}}$ can be linearly recovered within access $\ell$ from the
encoded vector $y = x M$ if there exist a set $S \subseteq \mathrm{Fin}\ n$ of at most $\ell$ nodes
and combining coefficients $c \in \mathbb{R}^n$ such that
$w \cdot x = \sum_{j \in S} c_j (x M)_j$ for all $x \in \mathbb{R}^k$. -/
def CanRecoverWithinAccess {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (ℓ : ℕ)
    (w : Fin k → ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ ℓ ∧ ∃ c : Fin n → ℝ, ∀ x : Fin k → ℝ,
    w ⬝ᵥ x = ∑ j ∈ S, c j * (x ᵥ* M) j

/-- Definitional expansion of `CanRecoverWithinAccess`. -/
theorem canRecoverWithinAccess_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (ℓ : ℕ)
    (w : Fin k → ℝ) :
    CanRecoverWithinAccess M ℓ w =
      (∃ S : Finset (Fin n), S.card ≤ ℓ ∧ ∃ c : Fin n → ℝ, ∀ x : Fin k → ℝ,
        w ⬝ᵥ x = ∑ j ∈ S, c j * (x ᵥ* M) j) := by rfl

@[simp, grind =]
theorem canRecoverWithinAccess_iff {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ} {ℓ : ℕ}
    {w : Fin k → ℝ} :
    CanRecoverWithinAccess M ℓ w ↔
      ∃ S : Finset (Fin n), S.card ≤ ℓ ∧ ∃ c : Fin n → ℝ, ∀ x : Fin k → ℝ,
        w ⬝ᵥ x = ∑ j ∈ S, c j * (x ᵥ* M) j := by rfl

/-- Increasing the allowed access budget $\ell$ preserves `CanRecoverWithinAccess`. -/
theorem CanRecoverWithinAccess.mono {k n ℓ₁ ℓ₂ : ℕ} {M : Matrix (Fin k) (Fin n) ℝ}
    {w : Fin k → ℝ} (hℓ : ℓ₁ ≤ ℓ₂) (h : CanRecoverWithinAccess M ℓ₁ w) :
    CanRecoverWithinAccess M ℓ₂ w := by
  rcases h with ⟨S, hS, c, hc⟩
  exact ⟨S, hS.trans hℓ, c, hc⟩

/-- Arbitrary-combiner recovery within access $\ell$: there exist at most $\ell$ nodes
$S \subseteq \mathrm{Fin}\ n$ and a (not necessarily linear) combining function
$\varphi : (S \to \mathbb{R}) \to \mathbb{R}$ such that
$w \cdot x = \varphi((x M)|_S)$ for all $x \in \mathbb{R}^k$. -/
def CanRecoverByCombiner {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (ℓ : ℕ)
    (w : Fin k → ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ ℓ ∧ ∃ φ : (S → ℝ) → ℝ, ∀ x : Fin k → ℝ,
    w ⬝ᵥ x = φ (fun j ↦ (x ᵥ* M) j.1)

/-- Definitional expansion of `CanRecoverByCombiner`. -/
theorem canRecoverByCombiner_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (ℓ : ℕ)
    (w : Fin k → ℝ) :
    CanRecoverByCombiner M ℓ w =
      (∃ S : Finset (Fin n), S.card ≤ ℓ ∧ ∃ φ : (S → ℝ) → ℝ, ∀ x : Fin k → ℝ,
        w ⬝ᵥ x = φ (fun j ↦ (x ᵥ* M) j.1)) := by rfl

@[simp, grind =]
theorem canRecoverByCombiner_iff {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℝ} {ℓ : ℕ}
    {w : Fin k → ℝ} :
    CanRecoverByCombiner M ℓ w ↔
      ∃ S : Finset (Fin n), S.card ≤ ℓ ∧ ∃ φ : (S → ℝ) → ℝ, ∀ x : Fin k → ℝ,
        w ⬝ᵥ x = φ (fun j ↦ (x ᵥ* M) j.1) := by rfl

/-- Because encoding $x \mapsto x M$ and the target functional $x \mapsto w \cdot x$ are linear,
recovery of $w \cdot x$ by any (possibly nonlinear) combiner from $|S| \le \ell$ accessed nodes is
equivalent to linear recovery `CanRecoverWithinAccess`. -/
theorem canRecoverWithinAccess_iff_canRecoverByCombiner {k n ℓ : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ) (w : Fin k → ℝ) :
    CanRecoverWithinAccess M ℓ w ↔ CanRecoverByCombiner M ℓ w := by
  classical
  constructor
  · rintro ⟨S, hS, c, hc⟩
    refine ⟨S, hS, fun v ↦ ∑ j : S, c j.1 * v j, fun x ↦ ?_⟩
    rw [hc x, ← Finset.sum_attach S fun j ↦ c j * (x ᵥ* M) j]
    rfl
  · rintro ⟨S, hS, φ, hφ⟩
    let T : (Fin k → ℝ) →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun x j ↦ (x ᵥ* M) j.1
        map_add' := fun x y ↦ by ext j; simp [Matrix.add_vecMul]
        map_smul' := fun r x ↦ by ext j; simp [Matrix.smul_vecMul] }
    let L : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ w ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add w x y
        map_smul' := fun r x ↦ dotProduct_smul r w x }
    have hker : LinearMap.ker T ≤ LinearMap.ker L := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hT0 : T x = T 0 := by rw [hx, map_zero]
      have hLx : L x = φ (T x) := hφ x
      have hL0 : L 0 = φ (T 0) := hφ 0
      rw [hLx, hT0, ← hL0, map_zero]
    let q₀ : (Fin k → ℝ) ⧸ LinearMap.ker T →ₗ[ℝ] ℝ := (LinearMap.ker T).liftQ L hker
    let q : LinearMap.range T →ₗ[ℝ] ℝ := q₀.comp T.quotKerEquivRange.symm.toLinearMap
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range T)
    have hK' : IsCompl (LinearMap.range (LinearMap.range T).subtype) K := by
      rwa [Submodule.range_subtype]
    have hinj : Function.Injective (LinearMap.range T).subtype := fun _ _ h ↦ Subtype.ext h
    let ψ : (S → ℝ) →ₗ[ℝ] ℝ :=
      q.comp (LinearMap.linearProjOfIsCompl K (LinearMap.range T).subtype hinj hK')
    have hψ : ∀ x : Fin k → ℝ, ψ (T x) = L x := by
      intro x
      have hx_mem : T x ∈ LinearMap.range T := ⟨x, rfl⟩
      dsimp [ψ]
      change q (LinearMap.linearProjOfIsCompl K (LinearMap.range T).subtype
        hinj hK' ((LinearMap.range T).subtype ⟨T x, hx_mem⟩)) = L x
      rw [LinearMap.linearProjOfIsCompl_apply_left]
      dsimp [q]
      change q₀ (T.quotKerEquivRange.symm (T.quotKerEquivRange (Submodule.Quotient.mk x))) = L x
      rw [LinearEquiv.symm_apply_apply]
      exact Submodule.liftQ_apply (LinearMap.ker T) L x
    let c : Fin n → ℝ := fun j ↦ if hj : j ∈ S then ψ (Pi.single ⟨j, hj⟩ 1) else 0
    refine ⟨S, hS, c, fun x ↦ ?_⟩
    have hTx : T x = ∑ j : S, T x j • (Pi.single j (1 : ℝ) : S → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
    calc
      w ⬝ᵥ x = L x := rfl
      _ = ψ (T x) := (hψ x).symm
      _ = ψ (∑ j : S, T x j • (Pi.single j (1 : ℝ) : S → ℝ)) := by rw [← hTx]
      _ = ∑ j : S, T x j * ψ (Pi.single j (1 : ℝ)) := by
            simp [map_sum, map_smul, smul_eq_mul]
      _ = ∑ j : S, c j.1 * (x ᵥ* M) j.1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [c, j.2, T, mul_comm]
      _ = ∑ j ∈ S, c j * (x ᵥ* M) j := Finset.sum_attach S fun j ↦ c j * (x ᵥ* M) j

end QueriesAndSystematic

/-! ### Protocols, Replication, Direct Sum, and Feasibility -/

section ProtocolsAndFeasibility

/-- An $\mathcal{A}$-protocol with parameters $(k, n, \ell)$ consists of a systematic linear
encoding matrix $M \in \mathbb{R}^{k \times n}$ such that for every quantized coefficient vector
$w \in \mathcal{A}^k$, the query $w x^{\mathsf{T}}$ can be recovered by accessing at most $\ell$
encoded nodes. -/
structure Protocol (A : Set ℝ) (k n ℓ : ℕ) where
  /-- The linear storage encoding matrix $M \in \mathbb{R}^{k \times n}$ mapping $x \mapsto x M$. -/
  encodingMatrix : Matrix (Fin k) (Fin n) ℝ
  /-- Systematicity of the encoding: each data symbol $x_i$ is stored uncoded in some node. -/
  isSystematic : IsSystematicMatrix encodingMatrix
  /-- Access and linear reconstruction guarantee for every query vector $w \in A^k$. -/
  recover : ∀ w : Fin k → ℝ, (∀ i, w i ∈ A) → CanRecoverWithinAccess encodingMatrix ℓ w

/-- Every systematic $\mathcal{A}$-protocol has storage $n$ at least the data dimension $k$. -/
theorem Protocol.k_le_n {A : Set ℝ} {k n ℓ : ℕ} (P : Protocol A k n ℓ) : k ≤ n :=
  le_of_isSystematicMatrix P.isSystematic

/-- An $\mathcal{A}$-protocol with access parameter $\ell_1$ remains valid for any larger access
budget $\ell_2 \ge \ell_1$. -/
def Protocol.mono_access {A : Set ℝ} {k n ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (P : Protocol A k n ℓ₁) : Protocol A k n ℓ₂ where
  encodingMatrix := P.encodingMatrix
  isSystematic := P.isSystematic
  recover w hw := (P.recover w hw).mono hℓ

@[simp, grind =]
theorem Protocol.mono_access_encodingMatrix {A : Set ℝ} {k n ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (P : Protocol A k n ℓ₁) :
    (P.mono_access hℓ).encodingMatrix = P.encodingMatrix := by rfl

/-- An $\mathcal{A}_2$-protocol restricts to an $\mathcal{A}_1$-protocol for any subset
$\mathcal{A}_1 \subseteq \mathcal{A}_2$. -/
def Protocol.anti_set {A₁ A₂ : Set ℝ} {k n ℓ : ℕ} (hA : A₁ ⊆ A₂)
    (P : Protocol A₂ k n ℓ) : Protocol A₁ k n ℓ where
  encodingMatrix := P.encodingMatrix
  isSystematic := P.isSystematic
  recover w hw := P.recover w fun i ↦ hA (hw i)

@[simp, grind =]
theorem Protocol.anti_set_encodingMatrix {A₁ A₂ : Set ℝ} {k n ℓ : ℕ} (hA : A₁ ⊆ A₂)
    (P : Protocol A₂ k n ℓ) :
    (P.anti_set hA).encodingMatrix = P.encodingMatrix := by rfl

/-- The block-diagonal replication of an encoding matrix $M \in \mathbb{R}^{m \times n_0}$ across
$t$ independent batches of size $m$. -/
def replicateMatrix {m n₀ : ℕ} (t : ℕ) (M : Matrix (Fin m) (Fin n₀) ℝ) :
    Matrix (Fin (t * m)) (Fin (t * n₀)) ℝ :=
  fun r c ↦
    if (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).1 then
      M (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2
    else 0

/-- Definitional expansion of `replicateMatrix`. -/
theorem replicateMatrix_def {m n₀ : ℕ} (t : ℕ) (M : Matrix (Fin m) (Fin n₀) ℝ) :
    replicateMatrix t M = fun r c ↦
      if (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).1 then
        M (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2
      else 0 := by rfl

@[simp, grind =]
theorem vecMul_replicateMatrix_apply {m n₀ t : ℕ} (M : Matrix (Fin m) (Fin n₀) ℝ)
    (x : Fin (t * m) → ℝ) (b : Fin t) (j : Fin n₀) :
    (x ᵥ* replicateMatrix t M) (finProdFinEquiv (b, j)) =
      ((fun i ↦ x (finProdFinEquiv (b, i))) ᵥ* M) j := by
  simp only [vecMul, dotProduct, replicateMatrix]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro hb
    exact False.elim (hb (Finset.mem_univ b))

/-- Batch replication of a base protocol $P$ of parameters $(m, n_0, \ell_0)$ across $t$ batches
produces an $\mathcal{A}$-protocol of parameters $(t m, t n_0, t \ell_0)$. -/
noncomputable def Protocol.replicate {A : Set ℝ} {m n₀ ℓ₀ : ℕ}
    (P : Protocol A m n₀ ℓ₀) (t : ℕ) : Protocol A (t * m) (t * n₀) (t * ℓ₀) where
  encodingMatrix := replicateMatrix t P.encodingMatrix
  isSystematic := by
    intro r
    let b : Fin t := (finProdFinEquiv.symm r).1
    let i : Fin m := (finProdFinEquiv.symm r).2
    obtain ⟨j, hj⟩ := P.isSystematic i
    refine ⟨finProdFinEquiv (b, j), fun x ↦ ?_⟩
    rw [vecMul_replicateMatrix_apply, hj]
    have hbi : (b, i) = finProdFinEquiv.symm r := Prod.mk.eta
    rw [hbi, Equiv.apply_symm_apply]
  recover := by
    classical
    intro w hw
    have hblock : ∀ b : Fin t, CanRecoverWithinAccess P.encodingMatrix ℓ₀
        (fun i : Fin m ↦ w (finProdFinEquiv (b, i))) :=
      fun b ↦ P.recover _ fun i ↦ hw (finProdFinEquiv (b, i))
    choose S_b hS_b c_b hc_b using hblock
    let emb (b : Fin t) : Fin n₀ ↪ Fin (t * n₀) :=
      ⟨fun j ↦ finProdFinEquiv (b, j), fun j₁ j₂ h ↦
        (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
    let S : Finset (Fin (t * n₀)) := Finset.univ.biUnion fun b : Fin t ↦ (S_b b).map (emb b)
    refine ⟨S, ?_, fun col ↦ c_b (finProdFinEquiv.symm col).1 (finProdFinEquiv.symm col).2,
      fun x ↦ ?_⟩
    · calc
        S.card ≤ ∑ b : Fin t, ((S_b b).map (emb b)).card := Finset.card_biUnion_le
        _ = ∑ b : Fin t, (S_b b).card := by simp
        _ ≤ ∑ _b : Fin t, ℓ₀ := Finset.sum_le_sum fun b _ ↦ hS_b b
        _ = t * ℓ₀ := by simp
    · have hdisj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint
          (fun b : Fin t ↦ (S_b b).map (emb b)) := by
        intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.mpr ?_
        intro col h₁ h₂
        rcases Finset.mem_map.mp h₁ with ⟨j₁, -, rfl⟩
        rcases Finset.mem_map.mp h₂ with ⟨j₂, -, h₂eq⟩
        have hpair := finProdFinEquiv.injective h₂eq
        exact hne (Prod.ext_iff.mp hpair).1.symm
      rw [Finset.sum_biUnion hdisj]
      have hdot : w ⬝ᵥ x = ∑ b : Fin t,
          (fun i : Fin m ↦ w (finProdFinEquiv (b, i))) ⬝ᵥ
            (fun i : Fin m ↦ x (finProdFinEquiv (b, i))) := by
        simp only [dotProduct]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      rw [hdot]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hc_b b (fun i : Fin m ↦ x (finProdFinEquiv (b, i))), Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hemb : emb b j = finProdFinEquiv (b, j) := rfl
      dsimp only
      rw [hemb, Equiv.symm_apply_apply, vecMul_replicateMatrix_apply]

@[simp, grind =]
theorem Protocol.replicate_encodingMatrix {A : Set ℝ} {m n₀ ℓ₀ : ℕ}
    (P : Protocol A m n₀ ℓ₀) (t : ℕ) :
    (P.replicate t).encodingMatrix = replicateMatrix t P.encodingMatrix := by rfl

/-- Block-diagonal sum $\mathrm{diag}(M_1, M_2)$ of two encoding matrices. -/
def blockDiagMatrix {k₁ n₁ k₂ n₂ : ℕ} (M₁ : Matrix (Fin k₁) (Fin n₁) ℝ)
    (M₂ : Matrix (Fin k₂) (Fin n₂) ℝ) :
    Matrix (Fin (k₁ + k₂)) (Fin (n₁ + n₂)) ℝ :=
  fun r c ↦
    if hr : r.1 < k₁ then
      if hc : c.1 < n₁ then M₁ ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
    else
      if hc : c.1 < n₁ then 0 else M₂ ⟨r.1 - k₁, by omega⟩ ⟨c.1 - n₁, by omega⟩

/-- Definitional expansion of `blockDiagMatrix`. -/
theorem blockDiagMatrix_def {k₁ n₁ k₂ n₂ : ℕ} (M₁ : Matrix (Fin k₁) (Fin n₁) ℝ)
    (M₂ : Matrix (Fin k₂) (Fin n₂) ℝ) :
    blockDiagMatrix M₁ M₂ = fun r c ↦
      if hr : r.1 < k₁ then
        if hc : c.1 < n₁ then M₁ ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
      else
        if hc : c.1 < n₁ then 0
        else M₂ ⟨r.1 - k₁, by omega⟩ ⟨c.1 - n₁, by omega⟩ := by rfl

@[simp, grind =]
theorem vecMul_blockDiagMatrix_castAdd {k₁ n₁ k₂ n₂ : ℕ} (M₁ : Matrix (Fin k₁) (Fin n₁) ℝ)
    (M₂ : Matrix (Fin k₂) (Fin n₂) ℝ) (x : Fin (k₁ + k₂) → ℝ) (j : Fin n₁) :
    (x ᵥ* blockDiagMatrix M₁ M₂) (Fin.castAdd n₂ j) =
      ((fun i ↦ x (Fin.castAdd k₂ i)) ᵥ* M₁) j := by
  simp only [vecMul, dotProduct, blockDiagMatrix, Fin.val_castAdd, j.isLt, ↓reduceDIte]
  rw [Fin.sum_univ_add]
  refine (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt])
    (Finset.sum_eq_zero fun i _ ↦ by simp)).trans (add_zero _)

@[simp, grind =]
theorem vecMul_blockDiagMatrix_natAdd {k₁ n₁ k₂ n₂ : ℕ} (M₁ : Matrix (Fin k₁) (Fin n₁) ℝ)
    (M₂ : Matrix (Fin k₂) (Fin n₂) ℝ) (x : Fin (k₁ + k₂) → ℝ) (j : Fin n₂) :
    (x ᵥ* blockDiagMatrix M₁ M₂) (Fin.natAdd n₁ j) =
      ((fun i ↦ x (Fin.natAdd k₁ i)) ᵥ* M₂) j := by
  simp only [vecMul, dotProduct, blockDiagMatrix, Fin.val_natAdd]
  have hj : ¬ n₁ + j.1 < n₁ := by omega
  rw [Fin.sum_univ_add]
  refine (congrArg₂ (· + ·)
    (Finset.sum_eq_zero fun i _ ↦ by simp [i.isLt, hj])
    (Finset.sum_congr rfl fun i _ ↦ by simp [hj])).trans (zero_add _)

/-- Block-diagonal direct sum of two $\mathcal{A}$-protocols $P_1, P_2$, encoding $k_1 + k_2$ data
symbols into $n_1 + n_2$ nodes with access budget $\ell_1 + \ell_2$. -/
noncomputable def Protocol.sum {A : Set ℝ} {k₁ n₁ ℓ₁ k₂ n₂ ℓ₂ : ℕ}
    (P₁ : Protocol A k₁ n₁ ℓ₁) (P₂ : Protocol A k₂ n₂ ℓ₂) :
    Protocol A (k₁ + k₂) (n₁ + n₂) (ℓ₁ + ℓ₂) where
  encodingMatrix := blockDiagMatrix P₁.encodingMatrix P₂.encodingMatrix
  isSystematic := by
    intro r
    by_cases hr : r.1 < k₁
    · obtain ⟨j, hj⟩ := P₁.isSystematic ⟨r.1, hr⟩
      refine ⟨Fin.castAdd n₂ j, fun x ↦ ?_⟩
      rw [vecMul_blockDiagMatrix_castAdd, hj]
      rfl
    · obtain ⟨j, hj⟩ := P₂.isSystematic ⟨r.1 - k₁, by omega⟩
      refine ⟨Fin.natAdd n₁ j, fun x ↦ ?_⟩
      rw [vecMul_blockDiagMatrix_natAdd, hj]
      congr 1; ext; dsimp; omega
  recover := by
    classical
    intro w hw
    let w₁ : Fin k₁ → ℝ := fun i ↦ w (Fin.castAdd k₂ i)
    let w₂ : Fin k₂ → ℝ := fun i ↦ w (Fin.natAdd k₁ i)
    obtain ⟨S₁, hS₁, c₁, hc₁⟩ := P₁.recover w₁ fun i ↦ hw (Fin.castAdd k₂ i)
    obtain ⟨S₂, hS₂, c₂, hc₂⟩ := P₂.recover w₂ fun i ↦ hw (Fin.natAdd k₁ i)
    let S : Finset (Fin (n₁ + n₂)) :=
      S₁.map (Fin.castAddEmb n₂) ∪ S₂.map (Fin.natAddEmb n₁)
    have hdisj : Disjoint (S₁.map (Fin.castAddEmb n₂)) (S₂.map (Fin.natAddEmb n₁)) := by
      refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
      rcases Finset.mem_map.mp hj₁ with ⟨j₁, -, rfl⟩
      rcases Finset.mem_map.mp hj₂ with ⟨j₂, -, heq⟩
      have hval := congrArg Fin.val heq
      simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd,
        Fin.val_natAdd] at hval
      omega
    have hcard : S.card ≤ ℓ₁ + ℓ₂ := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      exact Nat.add_le_add hS₁ hS₂
    let c : Fin (n₁ + n₂) → ℝ := fun j ↦
      if hj : j.1 < n₁ then c₁ ⟨j.1, hj⟩ else c₂ ⟨j.1 - n₁, by omega⟩
    refine ⟨S, hcard, c, fun x ↦ ?_⟩
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    have hsum₁ : (∑ j ∈ S₁, c (Fin.castAddEmb n₂ j) *
        (x ᵥ* blockDiagMatrix P₁.encodingMatrix P₂.encodingMatrix) (Fin.castAddEmb n₂ j)) =
        ∑ j ∈ S₁, c₁ j * ((fun i ↦ x (Fin.castAdd k₂ i)) ᵥ* P₁.encodingMatrix) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [c, j.isLt]
    have hsum₂ : (∑ j ∈ S₂, c (Fin.natAddEmb n₁ j) *
        (x ᵥ* blockDiagMatrix P₁.encodingMatrix P₂.encodingMatrix) (Fin.natAddEmb n₁ j)) =
        ∑ j ∈ S₂, c₂ j * ((fun i ↦ x (Fin.natAdd k₁ i)) ᵥ* P₂.encodingMatrix) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ¬ n₁ + j.1 < n₁ := by omega
      simp [c, hj]
    rw [hsum₁, hsum₂, ← hc₁ _, ← hc₂ _]
    simp only [dotProduct, w₁, w₂, Fin.sum_univ_add]

@[simp, grind =]
theorem Protocol.sum_encodingMatrix {A : Set ℝ} {k₁ n₁ ℓ₁ k₂ n₂ ℓ₂ : ℕ}
    (P₁ : Protocol A k₁ n₁ ℓ₁) (P₂ : Protocol A k₂ n₂ ℓ₂) :
    (P₁.sum P₂).encodingMatrix =
      blockDiagMatrix P₁.encodingMatrix P₂.encodingMatrix := by rfl

/-- A pair $(\alpha, \beta) \in \mathbb{R}^2$ of redundancy ratio $\alpha$ and access ratio $\beta$
is $\mathcal{A}$-feasible if there exists a sequence of $\mathcal{A}$-protocols with parameters
$(k_i, n_i, \ell_i)$ and strictly increasing data dimensions $k_i$ such that
$\lim_{i \to \infty} (n_i / k_i, \ell_i / k_i) = (\alpha, \beta)$. -/
def IsFeasiblePair (A : Set ℝ) (α β : ℝ) : Prop :=
  ∃ (k n ℓ : ℕ → ℕ), StrictMono k ∧
    (∀ i, Nonempty (Protocol A (k i) (n i) (ℓ i))) ∧
    Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (ℓ i : ℝ) / (k i : ℝ))) atTop (nhds (α, β))

/-- Definitional expansion of `IsFeasiblePair`. -/
theorem isFeasiblePair_def (A : Set ℝ) (α β : ℝ) :
    IsFeasiblePair A α β =
      (∃ (k n ℓ : ℕ → ℕ), StrictMono k ∧
        (∀ i, Nonempty (Protocol A (k i) (n i) (ℓ i))) ∧
        Tendsto (fun i ↦ ((n i : ℝ) / (k i : ℝ), (ℓ i : ℝ) / (k i : ℝ)))
          atTop (nhds (α, β))) := by rfl

/-- Componentwise limit characterization of `IsFeasiblePair`. -/
theorem isFeasiblePair_iff (A : Set ℝ) (α β : ℝ) :
    IsFeasiblePair A α β ↔
      ∃ (k n ℓ : ℕ → ℕ), StrictMono k ∧
        (∀ i, Nonempty (Protocol A (k i) (n i) (ℓ i))) ∧
        Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) atTop (nhds α) ∧
        Tendsto (fun i ↦ (ℓ i : ℝ) / (k i : ℝ)) atTop (nhds β) := by
  simp_rw [isFeasiblePair_def, Prod.tendsto_iff]

/-- Every $\mathcal{A}$-feasible pair $(\alpha, \beta)$ has redundancy ratio $\alpha \ge 1$. -/
theorem one_le_fst_of_isFeasiblePair {A : Set ℝ} {α β : ℝ}
    (h : IsFeasiblePair A α β) : 1 ≤ α := by
  rcases (isFeasiblePair_iff A α β).mp h with ⟨k, n, ℓ, hk, hP, hn_lim, -⟩
  refine ge_of_tendsto hn_lim (eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩)
  obtain ⟨P⟩ := hP i
  have hki_pos : 0 < k i := lt_of_lt_of_le hi (hk.id_le i)
  have hki_real : (0 : ℝ) < (k i : ℝ) := Nat.cast_pos.mpr hki_pos
  rw [one_le_div hki_real]
  exact Nat.cast_le.mpr P.k_le_n

/-- Every $\mathcal{A}$-feasible pair $(\alpha, \beta)$ has non-negative access ratio
$\beta \ge 0$. -/
theorem nonneg_snd_of_isFeasiblePair {A : Set ℝ} {α β : ℝ}
    (h : IsFeasiblePair A α β) : 0 ≤ β := by
  rcases (isFeasiblePair_iff A α β).mp h with ⟨k, n, ℓ, -, -, -, hℓ_lim⟩
  exact ge_of_tendsto' hℓ_lim fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Feasibility is monotone under enlarging the access ratio to a larger value only through a
fixed larger access ratio sequence; in particular any larger set restricts cleanly. -/
theorem IsFeasiblePair.anti_set {A₁ A₂ : Set ℝ} (hA : A₁ ⊆ A₂) {α β : ℝ}
    (h : IsFeasiblePair A₂ α β) : IsFeasiblePair A₁ α β := by
  rcases (isFeasiblePair_iff A₂ α β).mp h with ⟨k, n, ℓ, hk, hP, hn_lim, hℓ_lim⟩
  exact (isFeasiblePair_iff A₁ α β).mpr
    ⟨k, n, ℓ, hk, fun i ↦ ⟨(Classical.choice (hP i)).anti_set hA⟩, hn_lim, hℓ_lim⟩

/-- Any single $\mathcal{A}$-protocol of positive data dimension $m > 0$, storage $n_0$, and access
$\ell_0$ yields the $\mathcal{A}$-feasible pair $(n_0 / m, \ell_0 / m)$ via batch replication. -/
theorem isFeasiblePair_of_protocol {A : Set ℝ} {m n₀ ℓ₀ : ℕ} (hm : 0 < m)
    (P : Protocol A m n₀ ℓ₀) :
    IsFeasiblePair A ((n₀ : ℝ) / (m : ℝ)) ((ℓ₀ : ℝ) / (m : ℝ)) := by
  rw [isFeasiblePair_iff]
  refine ⟨fun i ↦ (i + 1) * m, fun i ↦ (i + 1) * n₀, fun i ↦ (i + 1) * ℓ₀, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hij 1) hm
  · exact fun i ↦ ⟨P.replicate (i + 1)⟩
  · have h_eq : (fun i : ℕ ↦ (((i + 1) * n₀ : ℕ) : ℝ) / (((i + 1) * m : ℕ) : ℝ)) =
        fun _ ↦ (n₀ : ℝ) / (m : ℝ) := by
      ext i
      have hi : (i : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      exact mul_div_mul_left (n₀ : ℝ) (m : ℝ) hi
    rw [h_eq]
    exact tendsto_const_nhds
  · have h_eq : (fun i : ℕ ↦ (((i + 1) * ℓ₀ : ℕ) : ℝ) / (((i + 1) * m : ℕ) : ℝ)) =
        fun _ ↦ (ℓ₀ : ℝ) / (m : ℝ) := by
      ext i
      have hi : (i : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      exact mul_div_mul_left (ℓ₀ : ℝ) (m : ℝ) hi
    rw [h_eq]
    exact tendsto_const_nhds

private lemma tendsto_floor_mul_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun i : ℕ ↦ ((min (i + 2) (Nat.floor (t * ((i : ℝ) + 2))) : ℕ) : ℝ) /
      ((i : ℝ) + 2)) atTop (nhds t) := by
  have hinv : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 2)) atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun i ↦ ?_
    dsimp; push_cast; ring
  have hlow_lim : Tendsto (fun i : ℕ ↦ t - 1 / ((i : ℝ) + 2)) atTop (nhds t) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds ?_ ?_
  · intro i
    have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hfl_le : (Nat.floor (t * ((i : ℝ) + 2)) : ℝ) ≤ (i : ℝ) + 2 := by
      have h1 : (Nat.floor (t * ((i : ℝ) + 2)) : ℝ) ≤ t * ((i : ℝ) + 2) :=
        Nat.floor_le (mul_nonneg ht0 hpos.le)
      nlinarith
    have hnat_le : Nat.floor (t * ((i : ℝ) + 2)) ≤ i + 2 := by
      exact_mod_cast
        (by simpa using hfl_le : (Nat.floor (t * ((i : ℝ) + 2)) : ℝ) ≤ ((i + 2 : ℕ) : ℝ))
    dsimp only
    rw [min_eq_right hnat_le]
    have hlt : t * ((i : ℝ) + 2) < (Nat.floor (t * ((i : ℝ) + 2)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
    linarith
  · intro i
    have hpos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hle : ((min (i + 2) (Nat.floor (t * ((i : ℝ) + 2))) : ℕ) : ℝ) ≤
        (Nat.floor (t * ((i : ℝ) + 2)) : ℝ) := by
      exact_mod_cast min_le_right (i + 2) _
    have hfl : (Nat.floor (t * ((i : ℝ) + 2)) : ℝ) ≤ t * ((i : ℝ) + 2) :=
      Nat.floor_le (mul_nonneg ht0 hpos.le)
    rw [div_le_iff₀ hpos]
    exact hle.trans hfl

/-- **Convexity of $\mathcal{A}$-feasible pairs (time-sharing)**: every convex combination of two
$\mathcal{A}$-feasible pairs $(\alpha_1, \beta_1)$ and $(\alpha_2, \beta_2)$ lies in the
$\mathcal{A}$-feasible set. -/
theorem IsFeasiblePair.convexCombo {A : Set ℝ} {α₁ β₁ α₂ β₂ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h₁ : IsFeasiblePair A α₁ β₁) (h₂ : IsFeasiblePair A α₂ β₂) :
    IsFeasiblePair A ((1 - t) * α₁ + t * α₂) ((1 - t) * β₁ + t * β₂) := by
  classical
  rcases (isFeasiblePair_iff A α₁ β₁).mp h₁ with ⟨k₁, n₁, ℓ₁, hk₁, hP₁, hn₁, hℓ₁⟩
  rcases (isFeasiblePair_iff A α₂ β₂).mp h₂ with ⟨k₂, n₂, ℓ₂, hk₂, hP₂, hn₂, hℓ₂⟩
  let u : ℕ → ℕ := fun i ↦ min (i + 2) (Nat.floor (t * ((i : ℝ) + 2)))
  let a : ℕ → ℕ := fun i ↦ (i + 2 - u i) * k₂ (i + 1)
  let b : ℕ → ℕ := fun i ↦ u i * k₁ (i + 1)
  let k : ℕ → ℕ := fun i ↦ a i * k₁ (i + 1) + b i * k₂ (i + 1)
  let n : ℕ → ℕ := fun i ↦ a i * n₁ (i + 1) + b i * n₂ (i + 1)
  let ℓ : ℕ → ℕ := fun i ↦ a i * ℓ₁ (i + 1) + b i * ℓ₂ (i + 1)
  have hk_eq : ∀ i : ℕ, k i = (i + 2) * k₁ (i + 1) * k₂ (i + 1) := by
    intro i
    have hu : u i ≤ i + 2 := min_le_left _ _
    calc
      k i = ((i + 2 - u i) + u i) * (k₁ (i + 1) * k₂ (i + 1)) := by
            dsimp [k, a, b]; ring
      _ = (i + 2) * k₁ (i + 1) * k₂ (i + 1) := by rw [Nat.sub_add_cancel hu]; ring
  have hk₁_pos : ∀ i : ℕ, 0 < k₁ (i + 1) := fun i ↦ by
    have h := hk₁.id_le (i + 1); dsimp at h; omega
  have hk₂_pos : ∀ i : ℕ, 0 < k₂ (i + 1) := fun i ↦ by
    have h := hk₂.id_le (i + 1); dsimp at h; omega
  have hk_mono : StrictMono k := by
    intro i j hij
    rw [hk_eq i, hk_eq j]
    have h1pos : 0 < k₁ (i + 1) := hk₁_pos i
    have h2pos : 0 < k₂ (i + 1) := hk₂_pos i
    have h1 : i + 2 < j + 2 := Nat.add_lt_add_right hij 2
    have h2 : k₁ (i + 1) < k₁ (j + 1) := hk₁ (Nat.add_lt_add_right hij 1)
    have h3 : k₂ (i + 1) < k₂ (j + 1) := hk₂ (Nat.add_lt_add_right hij 1)
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3
  have hP_comb : ∀ i : ℕ, Nonempty (Protocol A (k i) (n i) (ℓ i)) := by
    intro i
    exact ⟨((Classical.choice (hP₁ (i + 1))).replicate (a i)).sum
      ((Classical.choice (hP₂ (i + 1))).replicate (b i))⟩
  have hu_lim : Tendsto (fun i : ℕ ↦ (u i : ℝ) / ((i : ℝ) + 2)) atTop (nhds t) :=
    tendsto_floor_mul_div ht0 ht1
  have h1u_lim : Tendsto (fun i : ℕ ↦ (1 : ℝ) - (u i : ℝ) / ((i : ℝ) + 2))
      atTop (nhds (1 - t)) :=
    tendsto_const_nhds.sub hu_lim
  have hn₁' : Tendsto (fun i : ℕ ↦ (n₁ (i + 1) : ℝ) / (k₁ (i + 1) : ℝ)) atTop (nhds α₁) :=
    hn₁.comp (tendsto_add_atTop_nat 1)
  have hn₂' : Tendsto (fun i : ℕ ↦ (n₂ (i + 1) : ℝ) / (k₂ (i + 1) : ℝ)) atTop (nhds α₂) :=
    hn₂.comp (tendsto_add_atTop_nat 1)
  have hℓ₁' : Tendsto (fun i : ℕ ↦ (ℓ₁ (i + 1) : ℝ) / (k₁ (i + 1) : ℝ)) atTop (nhds β₁) :=
    hℓ₁.comp (tendsto_add_atTop_nat 1)
  have hℓ₂' : Tendsto (fun i : ℕ ↦ (ℓ₂ (i + 1) : ℝ) / (k₂ (i + 1) : ℝ)) atTop (nhds β₂) :=
    hℓ₂.comp (tendsto_add_atTop_nat 1)
  have hn_eq : (fun i : ℕ ↦ (n i : ℝ) / (k i : ℝ)) =
      fun i : ℕ ↦ (1 - (u i : ℝ) / ((i : ℝ) + 2)) * ((n₁ (i + 1) : ℝ) / (k₁ (i + 1) : ℝ)) +
        ((u i : ℝ) / ((i : ℝ) + 2)) * ((n₂ (i + 1) : ℝ) / (k₂ (i + 1) : ℝ)) := by
    ext i
    have hk₁_ne : (k₁ (i + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk₁_pos i).ne'
    have hk₂_ne : (k₂ (i + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk₂_pos i).ne'
    have hi_ne : (i : ℝ) + 2 ≠ 0 := by positivity
    have hu_le : u i ≤ i + 2 := min_le_left _ _
    rw [hk_eq i]
    dsimp [n, a, b]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hu_le]
    push_cast
    field_simp [hk₁_ne, hk₂_ne, hi_ne]
  have hℓ_eq : (fun i : ℕ ↦ (ℓ i : ℝ) / (k i : ℝ)) =
      fun i : ℕ ↦ (1 - (u i : ℝ) / ((i : ℝ) + 2)) * ((ℓ₁ (i + 1) : ℝ) / (k₁ (i + 1) : ℝ)) +
        ((u i : ℝ) / ((i : ℝ) + 2)) * ((ℓ₂ (i + 1) : ℝ) / (k₂ (i + 1) : ℝ)) := by
    ext i
    have hk₁_ne : (k₁ (i + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk₁_pos i).ne'
    have hk₂_ne : (k₂ (i + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk₂_pos i).ne'
    have hi_ne : (i : ℝ) + 2 ≠ 0 := by positivity
    have hu_le : u i ≤ i + 2 := min_le_left _ _
    rw [hk_eq i]
    dsimp [ℓ, a, b]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hu_le]
    push_cast
    field_simp [hk₁_ne, hk₂_ne, hi_ne]
  rw [isFeasiblePair_iff]
  refine ⟨k, n, ℓ, hk_mono, hP_comb, ?_, ?_⟩
  · rw [hn_eq]
    exact (h1u_lim.mul hn₁').add (hu_lim.mul hn₂')
  · rw [hℓ_eq]
    exact (h1u_lim.mul hℓ₁').add (hu_lim.mul hℓ₂')

/-- The set of all $\mathcal{A}$-feasible redundancy-access pairs $(\alpha, \beta) \in \mathbb{R}^2$
is convex. -/
theorem convex_setOf_isFeasiblePair (A : Set ℝ) :
    Convex ℝ {p : ℝ × ℝ | IsFeasiblePair A p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  have h1 : b ≤ 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  simpa [ha_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hp.convexCombo hb h1 hq

/-- A sequence of systematic encoding matrices $M_i \in \mathbb{R}^{k_i \times n_i}$ (independent of
any coefficient set) forms a **universal encoding scheme** for a target complexity scaling
$\beta_{\text{fn}} : \mathrm{Set}\ \mathbb{R} \to \mathbb{R}$ and redundancy ratio $\alpha$ if
$(k_i)$ is strictly increasing, $n_i / k_i \to \alpha$, and for every finite coefficient set
$A \subseteq \mathbb{R}$ there is an access budget sequence $\ell_{A,i}$ recovering all
$w \in A^{k_i}$ from $M_i$ with $\ell_{A,i} / k_i \to \beta_{\text{fn}}(A)$. -/
def IsUniversalEncodingSeq (α : ℝ) (βfn : Set ℝ → ℝ) (k n : ℕ → ℕ)
    (M : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℝ) : Prop :=
  StrictMono k ∧ (∀ i, IsSystematicMatrix (M i)) ∧
    Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) atTop (nhds α) ∧
    ∀ A : Set ℝ, A.Finite → ∃ ℓ : ℕ → ℕ,
      (∀ i, ∀ w : Fin (k i) → ℝ, (∀ j, w j ∈ A) → CanRecoverWithinAccess (M i) (ℓ i) w) ∧
      Tendsto (fun i ↦ (ℓ i : ℝ) / (k i : ℝ)) atTop (nhds (βfn A))

/-- Definitional expansion of `IsUniversalEncodingSeq`. -/
theorem isUniversalEncodingSeq_def (α : ℝ) (βfn : Set ℝ → ℝ) (k n : ℕ → ℕ)
    (M : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℝ) :
    IsUniversalEncodingSeq α βfn k n M =
      (StrictMono k ∧ (∀ i, IsSystematicMatrix (M i)) ∧
        Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) atTop (nhds α) ∧
        ∀ A : Set ℝ, A.Finite → ∃ ℓ : ℕ → ℕ,
          (∀ i, ∀ w : Fin (k i) → ℝ, (∀ j, w j ∈ A) → CanRecoverWithinAccess (M i) (ℓ i) w) ∧
          Tendsto (fun i ↦ (ℓ i : ℝ) / (k i : ℝ)) atTop (nhds (βfn A))) := by rfl

/-- Any universal encoding scheme for `(α, βfn)` produces `IsFeasiblePair A α (βfn A)` for every
finite coefficient set `A` using the exact same encoding scheme `(k, n, M)`. -/
theorem IsUniversalEncodingSeq.isFeasiblePair {α : ℝ} {βfn : Set ℝ → ℝ} {k n : ℕ → ℕ}
    {M : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℝ}
    (hU : IsUniversalEncodingSeq α βfn k n M) {A : Set ℝ} (hA : A.Finite) :
    IsFeasiblePair A α (βfn A) := by
  rcases hU with ⟨hk, hSys, hn_lim, hrec⟩
  obtain ⟨ℓ, hℓ_rec, hℓ_lim⟩ := hrec A hA
  exact (isFeasiblePair_iff A α (βfn A)).mpr
    ⟨k, n, ℓ, hk, fun i ↦ ⟨⟨M i, hSys i, hℓ_rec i⟩⟩, hn_lim, hℓ_lim⟩

end ProtocolsAndFeasibility

end Papers.arxiv_2405_05845
