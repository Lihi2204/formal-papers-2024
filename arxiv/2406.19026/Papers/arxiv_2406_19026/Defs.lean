module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Star.SubspaceQuantale
public import PaperLib.LinearAlgebra.LinearSet.TraceDuality
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.SimpleRing.Field
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Core Definitions and APIs for Completely Decomposable Rank-Metric Codes

This module establishes the foundational definitions and `@[simp]` / unfolding APIs used
throughout the formalization of Paolo Santonastaso's paper *"Completely decomposable rank-metric
codes"* (`arXiv:2406.19026`):

1. **Trace-dual subspaces (`traceDotBilin`, `traceDual`, `traceDualOne`)**: orthogonal
   complements of $\mathbb{F}_q$-subspaces of $\mathbb{F}_{q^m}^k$ and $\mathbb{F}_{q^m}$ with
   respect to $\mathrm{Tr}_{q^m/q}(u_1 v_1 + \dots + u_k v_k)$ and $\mathrm{Tr}_{q^m/q}(a b)$.
2. **Product of subspaces (`leftMulSubspace`, `subspaceStabSubalgebra`)**: left scalar
   multiplication $c U$ and the multiplicative stabilizer subalgebra
   $\{c \in E \mid c U \subseteq U\}$, complementing the canonical subspace product
   `Submodule.subspaceMul` (`PaperLib.Algebra.Star.SubspaceQuantale`).
3. **Rank-metric codes, supports, equivalence, and nondegeneracy**: `rankWeight`, `rankDist`,
   `rankMinDist`, `IsMRDCode`, `evalVec`, `rankSupport`, `codeSupport`, `codeMulMatrix`,
   `AreRankCodeEquiv`, and `IsNondegenerateCode`.
4. **Geometry of rank-metric codes**: `[n, k]` systems (`IsRankSystem`), associated systems of
   generator matrices (`systemOfMatrix`), $\mathrm{GL}(k, \mathbb{F}_{q^m})$ system equivalence
   (`AreSystemEquiv`), orthogonal hyperplanes (`vecOrth`), and geometric duals
   (`IsGeometricDual`).
5. **Completely decomposable codes, minimal codewords, shortening/puncturing, and geometric
   progression codes**: `piDirectSum`, `blockEmbed`, `blockDiagMatrix`,
   `HasWeightComplementaryForm`, `IsCompletelyDecomposableType`, `IsRankMinimalCodeword`,
   `IsRankMinimalCode`, `shortenedBlockCode`, `puncturedBlockCode`, `geomProgVec`,
   `geomProgSubspace`, and `geomProgCode`.

## Source correspondence

* `mainnew2.tex`:
  * Subsection 2.1 (L207–241): `traceDotBilin`, `traceDual`, `traceDualOne`.
  * Subsection 2.2 (L330–335): `leftMulSubspace`, `subspaceStabSubalgebra` (reusing
    `Submodule.subspaceMul` from `PaperLib.Algebra.Star.SubspaceQuantale`).
  * Subsection 2.3 (L391–416): `rankWeight`, `rankDist`, `rankMinDist`, `IsMRDCode`, `evalVec`,
    `rankSupport`, `codeSupport`, `codeMulMatrix`, `AreRankCodeEquiv`, `IsNondegenerateCode`.
  * Subsection 2.4 (L420–441): `IsRankSystem`, `systemOfMatrix`, `systemMulMatrix`,
    `AreSystemEquiv`, `vecOrth`.
  * Section 3 (L497–500, L519–528, L595–601, L681–683, L721–724): `piDirectSum`, `blockEmbed`,
    `blockDiagMatrix`, `HasWeightComplementaryForm`, `IsCompletelyDecomposableType`,
    `IsRankMinimalCodeword`, `IsRankMinimalCode`, `IsGeometricDual`.
  * Section 4 (L823–833, L918, L1256): `weightCount`, `codeWeightCount`, `shortenedBlockCode`,
    `puncturedBlockCode`, `geomProgVec`, `geomProgSubspace`, `geomProgCode`.

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Submodule TauCeti

/-! ### 1. Trace-Dual Subspaces -/

section TraceDualDefs

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- The trace-composed dot-product bilinear form `(u, v) ↦ Tr_{E/F}(∑ i, u i * v i)` on
`Fin k → E`. -/
noncomputable def traceDotBilin (k : ℕ) : (Fin k → E) →ₗ[F] (Fin k → E) →ₗ[F] F :=
  LinearMap.traceComposeSesqForm F (LinearMap.dotProductBilinForm E k) (fun _ ↦ rfl)

/-- Unfolding lemma for `traceDotBilin`. -/
theorem traceDotBilin_def (k : ℕ) :
    traceDotBilin F E k =
      LinearMap.traceComposeSesqForm F (LinearMap.dotProductBilinForm E k) (fun _ ↦ rfl) := by
  rw [traceDotBilin]

/-- Pointwise evaluation of `traceDotBilin`. -/
@[simp, grind =]
theorem traceDotBilin_apply (k : ℕ) (u v : Fin k → E) :
    traceDotBilin F E k u v = Algebra.trace F E (dotProduct u v) := by
  rw [traceDotBilin, LinearMap.traceComposeSesqForm_apply, LinearMap.dotProductBilinForm_apply]

variable {E}

/-- The trace-dual `U^{⊥'}` of an `F`-subspace `U ≤ (Fin k → E)` with respect to
`Tr_{E/F}(u ⬝ᵥ v)`. -/
noncomputable def traceDual {k : ℕ} (U : Submodule F (Fin k → E)) : Submodule F (Fin k → E) :=
  U.orthogonalBilin (traceDotBilin F E k)

/-- Unfolding lemma for `traceDual`. -/
theorem traceDual_def {k : ℕ} (U : Submodule F (Fin k → E)) :
    traceDual F U = U.orthogonalBilin (traceDotBilin F E k) := by
  rw [traceDual]

/-- Membership characterization for `traceDual`. -/
@[simp, grind =]
theorem mem_traceDual_iff {k : ℕ} {U : Submodule F (Fin k → E)} {v : Fin k → E} :
    v ∈ traceDual F U ↔ ∀ u ∈ U, Algebra.trace F E (dotProduct u v) = 0 := by
  simp only [traceDual, Submodule.mem_orthogonalBilin, traceDotBilin_apply]

/-- The one-dimensional trace-dual `W^{⊥*} = {b ∈ E | ∀ a ∈ W, Tr_{E/F}(a * b) = 0}` of an
`F`-subspace `W ≤ E`. -/
noncomputable def traceDualOne (W : Submodule F E) : Submodule F E where
  carrier := {b : E | ∀ a ∈ W, Algebra.trace F E (a * b) = 0}
  zero_mem' a _ := by simp
  add_mem' hb₁ hb₂ a ha := by rw [mul_add, map_add, hb₁ a ha, hb₂ a ha, add_zero]
  smul_mem' c _ hb a ha := by
    rw [mul_smul_comm, map_smul, hb a ha, smul_zero]

/-- Membership characterization for `traceDualOne`. -/
@[simp, grind =]
theorem mem_traceDualOne_iff {W : Submodule F E} {b : E} :
    b ∈ traceDualOne F W ↔ ∀ a ∈ W, Algebra.trace F E (a * b) = 0 := by
  rw [traceDualOne]
  rfl

end TraceDualDefs

/-! ### 2. Product of Subspaces and Stabilizer Subalgebra -/

section SubspaceProductDefs

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Left multiplication of an `F`-subspace `U ≤ E` by a scalar `c : E`. -/
def leftMulSubspace (c : E) (U : Submodule F E) : Submodule F E :=
  U.map (LinearMap.mulLeft F c)

/-- Unfolding lemma for `leftMulSubspace`. -/
theorem leftMulSubspace_def (c : E) (U : Submodule F E) :
    leftMulSubspace c U = U.map (LinearMap.mulLeft F c) := by
  rw [leftMulSubspace]

/-- Membership characterization for `leftMulSubspace`. -/
@[simp, grind =]
theorem mem_leftMulSubspace_iff {c : E} {U : Submodule F E} {x : E} :
    x ∈ leftMulSubspace c U ↔ ∃ u ∈ U, c * u = x := by
  rw [leftMulSubspace]
  exact Submodule.mem_map

variable (F)

/-- The multiplicative stabilizer subalgebra `{c ∈ E | ∀ u ∈ U, c * u ∈ U}` of an `F`-subspace
`U ≤ E`. -/
def subspaceStabSubalgebra (U : Submodule F E) : Subalgebra F E where
  carrier := {c : E | ∀ u ∈ U, c * u ∈ U}
  mul_mem' hc₁ hc₂ u hu := by
    rw [mul_assoc]
    exact hc₁ _ (hc₂ u hu)
  one_mem' u hu := by simpa using hu
  add_mem' hc₁ hc₂ u hu := by
    rw [add_mul]
    exact U.add_mem (hc₁ u hu) (hc₂ u hu)
  zero_mem' u _ := by simp
  algebraMap_mem' r u hu := by
    rw [← Algebra.smul_def]
    exact U.smul_mem r hu

/-- Membership characterization for `subspaceStabSubalgebra`. -/
@[simp, grind =]
theorem mem_subspaceStabSubalgebra_iff {U : Submodule F E} {c : E} :
    c ∈ subspaceStabSubalgebra F U ↔ ∀ u ∈ U, c * u ∈ U := by
  rw [subspaceStabSubalgebra]
  rfl

end SubspaceProductDefs

/-! ### 3. Rank-Metric Codes, Supports, and Equivalence -/

section RankCodeDefs

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- The rank weight `w(v) = dim_F ⟨v_1, ..., v_n⟩_F` of a vector `v : Fin n → E`. -/
noncomputable def rankWeight {n : ℕ} (v : Fin n → E) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range v))

/-- Unfolding lemma for `rankWeight`. -/
theorem rankWeight_def {n : ℕ} (v : Fin n → E) :
    rankWeight F v = Module.finrank F (Submodule.span F (Set.range v)) := by
  rw [rankWeight]

/-- The rank distance `d(u, v) = w(u - v)` between two vectors `u, v : Fin n → E`. -/
noncomputable def rankDist {n : ℕ} (u v : Fin n → E) : ℕ :=
  rankWeight F (u - v)

/-- Unfolding lemma for `rankDist`. -/
theorem rankDist_def {n : ℕ} (u v : Fin n → E) :
    rankDist F u v = rankWeight F (u - v) := by
  rw [rankDist]

/-- The minimum rank distance `d(C) = min {d(c₁, c₂) | c₁, c₂ ∈ C, c₁ ≠ c₂}` of a rank-metric
code `C : TauCeti.LinearCode E (Fin n)`. -/
noncomputable def rankMinDist {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) : ℕ :=
  sInf {d : ℕ | ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ rankDist F c₁ c₂ = d}

/-- Unfolding lemma for `rankMinDist`. -/
theorem rankMinDist_def {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) :
    rankMinDist F C = sInf {d : ℕ | ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ rankDist F c₁ c₂ = d} := by
  rw [rankMinDist]

variable (E)

/-- An `[n, k, d]_{E/F}` rank-metric code `C` is a maximum rank distance (MRD) code when it has
`E`-dimension `k ≥ 1`, minimum rank distance `d ≤ min n [E : F] + 1`, and attains the Singleton-like
bound `[E : F] * k = max [E : F] n * (min n [E : F] - d + 1)`. -/
def IsMRDCode (n k d : ℕ) (C : TauCeti.LinearCode E (Fin n)) : Prop :=
  Module.finrank E C = k ∧ 1 ≤ k ∧ rankMinDist F C = d ∧
    d ≤ min n (Module.finrank F E) + 1 ∧
    Module.finrank F E * k = max (Module.finrank F E) n * (min n (Module.finrank F E) - d + 1)

variable {E}

/-- The `F`-linear evaluation map `x ↦ ∑ i, x i • v i` from `Fin n → F` to `E` associated with a
vector `v : Fin n → E`. -/
def evalVec {n : ℕ} (v : Fin n → E) : (Fin n → F) →ₗ[F] E where
  toFun x := ∑ i : Fin n, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- Pointwise evaluation of `evalVec`. -/
@[simp, grind =]
theorem evalVec_apply {n : ℕ} (v : Fin n → E) (x : Fin n → F) :
    evalVec F v x = ∑ i : Fin n, x i • v i := by
  rw [evalVec]
  rfl

/-- The basis-independent rank support `supp(v) ≤ (Fin n → F)` of `v : Fin n → E`, defined as the
Euclidean orthogonal complement of `ker(x ↦ ∑ i, x i • v i)`. -/
def rankSupport {n : ℕ} (v : Fin n → E) : Submodule F (Fin n → F) :=
  Submodule.euclideanDual (LinearMap.ker (evalVec F v))

/-- Unfolding lemma for `rankSupport`. -/
theorem rankSupport_def {n : ℕ} (v : Fin n → E) :
    rankSupport F v = Submodule.euclideanDual (LinearMap.ker (evalVec F v)) := by
  rw [rankSupport]

/-- The rank support `supp(C) = ∑ c ∈ C, supp(c)` of a rank-metric code
`C : TauCeti.LinearCode E (Fin n)`. -/
def codeSupport {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) : Submodule F (Fin n → F) :=
  ⨆ c ∈ C, rankSupport F c

/-- Unfolding lemma for `codeSupport`. -/
theorem codeSupport_def {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) :
    codeSupport F C = ⨆ c ∈ C, rankSupport F c := by
  rw [codeSupport]

/-- Right multiplication `C · A = {c ᵥ* A | c ∈ C}` of a code `C : TauCeti.LinearCode E (Fin n)`
by an `F`-matrix `A : Matrix (Fin n) (Fin n) F`. -/
noncomputable def codeMulMatrix {n : ℕ} (C : TauCeti.LinearCode E (Fin n))
    (A : Matrix (Fin n) (Fin n) F) : TauCeti.LinearCode E (Fin n) :=
  C.map (Matrix.vecMulLinear (A.map (algebraMap F E)))

/-- Unfolding lemma for `codeMulMatrix`. -/
theorem codeMulMatrix_def {n : ℕ} (C : TauCeti.LinearCode E (Fin n))
    (A : Matrix (Fin n) (Fin n) F) :
    codeMulMatrix F C A = C.map (Matrix.vecMulLinear (A.map (algebraMap F E))) := by
  rw [codeMulMatrix]

/-- Membership characterization for `codeMulMatrix`. -/
@[simp, grind =]
theorem mem_codeMulMatrix_iff {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {A : Matrix (Fin n) (Fin n) F} {y : Fin n → E} :
    y ∈ codeMulMatrix F C A ↔ ∃ c ∈ C, c ᵥ* A.map (algebraMap F E) = y := by
  rw [codeMulMatrix]
  exact Submodule.mem_map

/-- Two rank-metric codes `C, C' : TauCeti.LinearCode E (Fin n)` are `GL(n, F)`-equivalent if
`C' = C · A` for some invertible matrix `A ∈ GL(n, F)`. -/
def AreRankCodeEquiv {n : ℕ} (C C' : TauCeti.LinearCode E (Fin n)) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin n) F, C' = codeMulMatrix F C A.1

/-- A rank-metric code `C : TauCeti.LinearCode E (Fin n)` is nondegenerate if `supp(C) = ⊤`. -/
def IsNondegenerateCode {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) : Prop :=
  codeSupport F C = ⊤

end RankCodeDefs

/-! ### 4. Geometry of Rank-Metric Codes (Systems) -/

section RankSystemDefs

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- An `[n, k]_{E/F}` system is an `F`-subspace `U ≤ (Fin k → E)` of `F`-dimension `n` whose
`E`-span is the entire space `Fin k → E`. -/
def IsRankSystem (n k : ℕ) (U : Submodule F (Fin k → E)) : Prop :=
  Module.finrank F U = n ∧ Submodule.span E (U : Set (Fin k → E)) = ⊤

variable {E}

/-- The `F`-subspace of `Fin k → E` spanned by the columns of `G : Matrix (Fin k) (Fin n) E`. -/
def systemOfMatrix {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) : Submodule F (Fin k → E) :=
  Submodule.span F (Set.range G.transpose)

/-- Unfolding lemma for `systemOfMatrix`. -/
theorem systemOfMatrix_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    systemOfMatrix F G = Submodule.span F (Set.range G.transpose) := by
  rw [systemOfMatrix]

variable {F} (E)

/-- Right multiplication `U · B = {x ᵥ* B | x ∈ U}` of an `F`-subspace `U ≤ (Fin k → E)` by a
matrix `B : Matrix (Fin k) (Fin k) E`. -/
noncomputable def systemMulMatrix {k : ℕ} (U : Submodule F (Fin k → E))
    (B : Matrix (Fin k) (Fin k) E) : Submodule F (Fin k → E) :=
  U.map ((Matrix.vecMulLinear B).restrictScalars F)

/-- Unfolding lemma for `systemMulMatrix`. -/
theorem systemMulMatrix_def {k : ℕ} (U : Submodule F (Fin k → E))
    (B : Matrix (Fin k) (Fin k) E) :
    systemMulMatrix E U B = U.map ((Matrix.vecMulLinear B).restrictScalars F) := by
  rw [systemMulMatrix]

/-- Membership characterization for `systemMulMatrix`. -/
@[simp, grind =]
theorem mem_systemMulMatrix_iff {k : ℕ} {U : Submodule F (Fin k → E)}
    {B : Matrix (Fin k) (Fin k) E} {y : Fin k → E} :
    y ∈ systemMulMatrix E U B ↔ ∃ x ∈ U, x ᵥ* B = y := by
  rw [systemMulMatrix]
  exact Submodule.mem_map

/-- Two `F`-subspaces `U, U' ≤ (Fin k → E)` are `GL(k, E)`-equivalent if `U' = U · B` for some
`B ∈ GL(k, E)`. -/
def AreSystemEquiv {k : ℕ} (U U' : Submodule F (Fin k → E)) : Prop :=
  ∃ B : Matrix.GeneralLinearGroup (Fin k) E, U' = systemMulMatrix E U B.1

/-- The orthogonal hyperplane `x^⊥ = {y : Fin k → E | dotProduct x y = 0}` of a vector
`x : Fin k → E`. -/
def vecOrth {k : ℕ} (x : Fin k → E) : Submodule E (Fin k → E) where
  carrier := {y : Fin k → E | dotProduct x y = 0}
  zero_mem' := dotProduct_zero x
  add_mem' hy₁ hy₂ := by
    change dotProduct x _ = 0
    rw [dotProduct_add, hy₁, hy₂, add_zero]
  smul_mem' c y hy := by
    change dotProduct x _ = 0
    rw [dotProduct_smul, hy, smul_zero]

/-- Membership characterization for `vecOrth`. -/
@[simp, grind =]
theorem mem_vecOrth_iff {k : ℕ} {x y : Fin k → E} :
    y ∈ vecOrth E x ↔ dotProduct x y = 0 := by
  rw [vecOrth]
  rfl

variable (F)

/-- A code `C' : TauCeti.LinearCode E (Fin n')` is a geometric dual of a nondegenerate
`[n, k]` code `C : TauCeti.LinearCode E (Fin n)` if `C` and `C'` are nondegenerate and there
exist `k × n` and `k × n'` generator matrices `G` of `C` and `G'` of `C'` (with
`dim_E C = k`) whose associated systems `U` and `U'` satisfy `dim_F(U ∩ ⟨v⟩_E) < [E : F]` for
all `v` and `U' = U^{⊥'}`. -/
def IsGeometricDual {n n' : ℕ} (C : TauCeti.LinearCode E (Fin n))
    (C' : TauCeti.LinearCode E (Fin n')) : Prop :=
  IsNondegenerateCode F C ∧ IsNondegenerateCode F C' ∧
    ∃ (k : ℕ) (G : Matrix (Fin k) (Fin n) E) (G' : Matrix (Fin k) (Fin n') E),
      Module.finrank E C = k ∧ C.IsGeneratorMatrix G ∧ C'.IsGeneratorMatrix G' ∧
        (∀ v : Fin k → E,
          Module.finrank F
            ↥(systemOfMatrix F G ⊓ (Submodule.span E {v}).restrictScalars F) <
              Module.finrank F E) ∧
        systemOfMatrix F G' = traceDual F (systemOfMatrix F G)

end RankSystemDefs

/-! ### 5. Completely Decomposable Codes, Minimal Codewords, and Special Families -/

section CompletelyDecomposableDefs

variable {E : Type*} [Field E]

/-- External direct sum `C_0 ⊕ ... ⊕ C_{k-1}` of `k` linear codes `C_i ≤ (Fin (ns i) → E)`,
flattened to length `∑ i, ns i` via `finSigmaFinEquiv`. -/
def piDirectSum {k : ℕ} {ns : Fin k → ℕ}
    (Cs : ∀ i : Fin k, TauCeti.LinearCode E (Fin (ns i))) :
    TauCeti.LinearCode E (Fin (∑ i, ns i)) where
  carrier := {v : Fin (∑ i, ns i) → E |
    ∀ i : Fin k, (fun j : Fin (ns i) ↦ v (finSigmaFinEquiv ⟨i, j⟩)) ∈ Cs i}
  zero_mem' i := (Cs i).zero_mem
  add_mem' hu hv i := (Cs i).add_mem (hu i) (hv i)
  smul_mem' c _ hv i := (Cs i).smul_mem c (hv i)

/-- Membership characterization for `piDirectSum`. -/
@[simp, grind =]
theorem mem_piDirectSum_iff {k : ℕ} {ns : Fin k → ℕ}
    {Cs : ∀ i : Fin k, TauCeti.LinearCode E (Fin (ns i))}
    {v : Fin (∑ i, ns i) → E} :
    v ∈ piDirectSum Cs ↔
      ∀ i : Fin k, (fun j : Fin (ns i) ↦ v (finSigmaFinEquiv ⟨i, j⟩)) ∈ Cs i := by
  rw [piDirectSum]
  rfl

/-- The `i`-th block-embedded codeword `(0, ..., 0, u, 0, ..., 0)` of length `∑ j, ns j`. -/
def blockEmbed {k : ℕ} (ns : Fin k → ℕ) (i : Fin k) (u : Fin (ns i) → E) :
    Fin (∑ j, ns j) → E :=
  fun idx ↦
    if h : (finSigmaFinEquiv.symm idx).1 = i then
      u (h ▸ (finSigmaFinEquiv.symm idx).2)
    else 0

/-- Evaluation of `blockEmbed` on `finSigmaFinEquiv ⟨i, j⟩`. -/
@[simp, grind =]
theorem blockEmbed_apply_self {k : ℕ} (ns : Fin k → ℕ) (i : Fin k) (u : Fin (ns i) → E)
    (j : Fin (ns i)) :
    blockEmbed ns i u (finSigmaFinEquiv ⟨i, j⟩) = u j := by
  rw [blockEmbed]
  generalize hp : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩) = p
  rw [Equiv.symm_apply_apply] at hp
  subst hp
  exact dite_eq_left rfl

/-- Evaluation of `blockEmbed` on `finSigmaFinEquiv ⟨i', j⟩` for `i' ≠ i`. -/
@[simp]
theorem blockEmbed_apply_of_ne {k : ℕ} (ns : Fin k → ℕ) {i i' : Fin k} (hne : i' ≠ i)
    (u : Fin (ns i) → E) (j : Fin (ns i')) :
    blockEmbed ns i u (finSigmaFinEquiv ⟨i', j⟩) = 0 := by
  rw [blockEmbed]
  simp [hne]

/-- The block-diagonal generator matrix `u_0 ⊕ ... ⊕ u_{k-1} : Matrix (Fin k) (Fin (∑ i, ns i)) E`
whose `i`-th row is `blockEmbed ns i (us i)`. -/
def blockDiagMatrix {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i : Fin k, Fin (ns i) → E) :
    Matrix (Fin k) (Fin (∑ i, ns i)) E :=
  Matrix.of fun i idx ↦ blockEmbed ns i (us i) idx

/-- Entry evaluation of `blockDiagMatrix`. -/
@[simp, grind =]
theorem blockDiagMatrix_apply {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i : Fin k, Fin (ns i) → E)
    (i : Fin k) (idx : Fin (∑ i, ns i)) :
    blockDiagMatrix us i idx = blockEmbed ns i (us i) idx := by
  rw [blockDiagMatrix, Matrix.of_apply]

variable (F : Type*) [Field F] [Algebra F E]

/-- A matrix `G : Matrix (Fin k) (Fin (∑ i, ns i)) E` is in weight complementary form if
`G = blockDiagMatrix us` where each block row `us i` has full rank weight `ns i`. -/
def HasWeightComplementaryForm {k : ℕ} (ns : Fin k → ℕ)
    (G : Matrix (Fin k) (Fin (∑ i, ns i)) E) : Prop :=
  ∃ us : ∀ i : Fin k, Fin (ns i) → E,
    (∀ i : Fin k, rankWeight F (us i) = ns i) ∧ G = blockDiagMatrix us

/-- An `[n, k]_{E/F}` code `C` is completely decomposable of type `ns : Fin k → ℕ`
(`[E : F] > ns 0 ≥ ... ≥ ns (k - 1) ≥ 1`, `n = ∑ i, ns i`) if `C` is `GL(n, F)`-equivalent to
`piDirectSum (fun i ↦ Submodule.span E {us i})` where each `us i` has rank weight `ns i`. -/
def IsCompletelyDecomposableType {n k : ℕ} (C : TauCeti.LinearCode E (Fin n))
    (ns : Fin k → ℕ) : Prop :=
  Antitone ns ∧ (∀ i : Fin k, 1 ≤ ns i) ∧ (∀ i : Fin k, ns i < Module.finrank F E) ∧
    ∃ (hn : n = ∑ i : Fin k, ns i) (us : ∀ i : Fin k, Fin (ns i) → E),
      (∀ i : Fin k, rankWeight F (us i) = ns i) ∧
        AreRankCodeEquiv F
          (C.map (LinearEquiv.funCongrLeft E E (finCongr hn).symm).toLinearMap)
          (piDirectSum fun i : Fin k ↦ Submodule.span E {us i})

/-- A nonzero codeword `c ∈ C` is a minimal codeword in the rank metric if every nonzero
codeword `c' ∈ C` with `supp(c') ≤ supp(c)` satisfies `c = α • c'` for some `α ≠ 0`. -/
def IsRankMinimalCodeword {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) (c : Fin n → E) : Prop :=
  c ∈ C ∧ c ≠ 0 ∧
    ∀ c' ∈ C, c' ≠ 0 → rankSupport F c' ≤ rankSupport F c → ∃ α : E, α ≠ 0 ∧ c = α • c'

/-- A rank-metric code `C` is minimal if every nonzero codeword of `C` is minimal. -/
def IsRankMinimalCode {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) : Prop :=
  ∀ c ∈ C, c ≠ 0 → IsRankMinimalCodeword F C c

/-- The number `A_i(S)` of vectors in a set `S : Set (Fin n → E)` having rank weight `i`. -/
noncomputable def weightCount {n : ℕ} (S : Set (Fin n → E)) (i : ℕ) : ℕ :=
  Set.ncard {v : Fin n → E | v ∈ S ∧ rankWeight F v = i}

/-- Unfolding lemma for `weightCount`. -/
theorem weightCount_def {n : ℕ} (S : Set (Fin n → E)) (i : ℕ) :
    weightCount F S i = Set.ncard {v : Fin n → E | v ∈ S ∧ rankWeight F v = i} := by
  rw [weightCount]

/-- The number `A_i(C)` of codewords in `C : TauCeti.LinearCode E (Fin n)` having rank weight `i`.
-/
noncomputable def codeWeightCount {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) (i : ℕ) : ℕ :=
  weightCount F (C : Set (Fin n → E)) i

/-- Unfolding lemma for `codeWeightCount`. -/
theorem codeWeightCount_def {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) (i : ℕ) :
    codeWeightCount F C i = weightCount F (C : Set (Fin n → E)) i := by
  rw [codeWeightCount]

variable {F}

/-- The `t`-shortened block code `Σ(C, t)` (0-indexed `t : ℕ`) consisting of codewords
`∑ i, α i • blockEmbed ns i (us i)` with `α i = 0` for `i < t`. -/
def shortenedBlockCode {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i : Fin k, Fin (ns i) → E) (t : ℕ) :
    TauCeti.LinearCode E (Fin (∑ i, ns i)) where
  carrier := {c : Fin (∑ i, ns i) → E |
    ∃ α : Fin k → E, (∀ i : Fin k, (i : ℕ) < t → α i = 0) ∧
      c = ∑ i : Fin k, α i • blockEmbed ns i (us i)}
  zero_mem' := ⟨0, fun _ _ ↦ rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩
    refine ⟨α + β, fun i hi ↦ by simp [hα i hi, hβ i hi], ?_⟩
    simp [add_smul, Finset.sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨α, hα, rfl⟩
    refine ⟨c • α, fun i hi ↦ by simp [hα i hi], ?_⟩
    simp [mul_smul, Finset.smul_sum]

/-- Membership characterization for `shortenedBlockCode`. -/
@[simp, grind =]
theorem mem_shortenedBlockCode_iff {k : ℕ} {ns : Fin k → ℕ}
    {us : ∀ i : Fin k, Fin (ns i) → E} {t : ℕ} {c : Fin (∑ i, ns i) → E} :
    c ∈ shortenedBlockCode us t ↔
      ∃ α : Fin k → E, (∀ i : Fin k, (i : ℕ) < t → α i = 0) ∧
        c = ∑ i : Fin k, α i • blockEmbed ns i (us i) := by
  rw [shortenedBlockCode]
  rfl

/-- Block index `t + j : Fin k` for `j : Fin (k - t)`. -/
def puncturedBlockIdx (k t : ℕ) (j : Fin (k - t)) : Fin k :=
  ⟨t + j, by omega⟩

/-- Unfolding lemma for `puncturedBlockIdx`. -/
theorem puncturedBlockIdx_def (k t : ℕ) (j : Fin (k - t)) :
    puncturedBlockIdx k t j = ⟨t + j, by omega⟩ := by
  rw [puncturedBlockIdx]

/-- Value of `puncturedBlockIdx k t j`. -/
@[simp, grind =]
theorem val_puncturedBlockIdx (k t : ℕ) (j : Fin (k - t)) :
    (puncturedBlockIdx k t j : ℕ) = t + j := by
  rw [puncturedBlockIdx]

/-- The `t`-punctured block code `Π(C, t)` (0-indexed `t ≤ k`) obtained by keeping the last
`k - t` blocks `us (t + j)`. -/
def puncturedBlockCode {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i : Fin k, Fin (ns i) → E) (t : ℕ) :
    TauCeti.LinearCode E (Fin (∑ j : Fin (k - t), ns (puncturedBlockIdx k t j))) :=
  piDirectSum fun j : Fin (k - t) ↦
    Submodule.span E {us (puncturedBlockIdx k t j)}

/-- Unfolding lemma for `puncturedBlockCode`. -/
theorem puncturedBlockCode_def {k : ℕ} {ns : Fin k → ℕ}
    (us : ∀ i : Fin k, Fin (ns i) → E) (t : ℕ) :
    puncturedBlockCode us t =
      piDirectSum fun j : Fin (k - t) ↦ Submodule.span E {us (puncturedBlockIdx k t j)} := by
  rw [puncturedBlockCode]

/-- The geometric progression vector `u_{λ, t} = (1, λ, ..., λ^{t-1}) : Fin t → E`. -/
def geomProgVec (lam : E) (t : ℕ) : Fin t → E :=
  fun j ↦ lam ^ (j : ℕ)

/-- Entry evaluation of `geomProgVec`. -/
@[simp, grind =]
theorem geomProgVec_apply (lam : E) (t : ℕ) (j : Fin t) :
    geomProgVec lam t j = lam ^ (j : ℕ) := by
  rw [geomProgVec]

variable (F)

/-- The `F`-subspace `U_{λ, t} = ⟨1, λ, ..., λ^{t-1}⟩_F ≤ E`. -/
def geomProgSubspace (lam : E) (t : ℕ) : Submodule F E :=
  Submodule.span F (Set.range (geomProgVec lam t))

/-- Unfolding lemma for `geomProgSubspace`. -/
theorem geomProgSubspace_def (lam : E) (t : ℕ) :
    geomProgSubspace F lam t = Submodule.span F (Set.range (geomProgVec lam t)) := by
  rw [geomProgSubspace]

variable {F}

/-- The `1`-dimensional code `C_{λ, t} = ⟨u_{λ, t}⟩_E` generated by `geomProgVec lam t`. -/
def geomProgCode (lam : E) (t : ℕ) : TauCeti.LinearCode E (Fin t) :=
  Submodule.span E {geomProgVec lam t}

/-- Unfolding lemma for `geomProgCode`. -/
theorem geomProgCode_def (lam : E) (t : ℕ) :
    geomProgCode lam t = Submodule.span E {geomProgVec lam t} := by
  rw [geomProgCode]

end CompletelyDecomposableDefs

end Papers.arxiv_2406_19026
