module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2410_19161.GoodPaths
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Pathwise Boundedness Along Admissible Paths

Formalizes Section 2.4 of Falkowski and Lidgren (`arXiv:2410.19161v1`): filtration-preserving
algebras `frakSFilt`, `interFiltration`, `truncFiltration`, `kerFiltration`, analytic pathwise
boundedness `frakSIdPwCont p.eval ⊆ frakSFilt (kerFiltration p)`, good-path rigidity, and the
discrete, matrix, and polynomial pathwise remarks, under standard Lean axioms.

## Source correspondence
* `definition:frakS-filtration` & Notation (`conjugating-by-singular-operators-v11.tex`,
  lines 956–971): `frakSFilt`, `frakSFiltSubalgebra`, `interFiltration`, `truncFiltration`,
  `kerFiltration`.
* `prop:truncated-filtration` (972–980): `frakSFilt_truncFiltration_antitone`,
  `frakSFilt_truncFiltration_zero_eq_frakSKer`, `frakSFilt_subset_frakSKer`,
  `AdmissiblePath.frakSFilt_kerFiltration_subset_frakSKer`.
* Unlabelled kernel-intersection Proposition (982–995):
  `AdmissiblePath.iInf_ker_fullCoeff_eq_bot`,
  `AdmissiblePath.exists_enat_biInf_ker_fullCoeff_eq_bot`,
  `AdmissiblePath.frakSFilt_truncFiltration_eq_of_enat_biInf_eq_bot`,
  `AdmissiblePath.frakSFilt_truncFiltration_eq_of_biInf_eq_bot`,
  `AdmissiblePath.exists_nat_iInf_ker_fullCoeff_eq_bot`.
* `prop:analytic-paths-boundedness-criterion` (997–1019) & linear Remark (1020–1026):
  `AdmissiblePath.frakSIdPwCont_subset_frakSFilt`,
  `AdmissiblePath.IsLinear.ker_inf_ker_e_zero_eq_bot`,
  `AdmissiblePath.IsLinear.kerFiltration_eq_bot_of_pos`,
  `AdmissiblePath.IsLinear.frakSFilt_kerFiltration_eq_frakSKer`,
  `AdmissiblePath.IsLinear.frakSIdPwCont_subset_frakSKer`.
* `thm:good-path-truncation-rigidity` (1030–1042) & `corollary:good-path-rigidity-in-kernels`
  (1043–1052): `GoodPath.frakSFilt_kerFiltration_eq_frakSKer`,
  `GoodPath.frakSC_eq_frakSFilt_kerFiltration`, `GoodPath.frakSIdPwCont_eq_frakSFilt_chain`,
  `GoodPath.frakSFilt_truncFiltration_eq_frakSKer`, `GoodPath.frakSFilt_truncFiltration_eq`,
  `le_or_inf_eq_bot_of_mapsTo_imp_mapsTo_inf`, `GoodPath.ker_inf_ker_fullCoeff_one_eq_bot`,
  `GoodPath.kerFiltration_eq_bot_of_pos`, `GoodPath.exists_ker_rigidity`.
* Binary & countable interleaving Remarks (1053–1059): `interleaveUnits`, `tendsto_interleaveUnits`,
  `frakSPw_interleaveUnits`, `frakSIdPw_interleaveUnits`, `diagIndex`, `diagPair`,
  `diagPair_diagIndex`, `diagIndex_diagPair`, `diagPair_injective`, `diagPair_surjective`,
  `tendsto_diagPair_cofinite`, `countableInterleaveUnits`, `tendsto_countableInterleaveUnits`,
  `frakSPw_countableInterleaveUnits_subset`, `frakSIdPw_countableInterleaveUnits_subset`,
  `mem_frakSPw_countableInterleaveUnits_iff`, `frakSPw_countableInterleaveUnits_eq_iInter`.
* Intertwining & `n² × n²` `L^∞` matrix Remarks (1060–1078): `conj_eq_of_unit_mul_eq`,
  `mem_frakSPw_of_eventually_intertwine`, `mem_frakSPw_of_intertwine`,
  `mem_frakSIdPw_of_intertwine`, `conjModCLM`, `coe_conjModCLM`, `conjModCLM_apply`,
  `mem_frakSPw_iff_conjModCLM`, `elemMatrixCLM`, `clmCoord`, `conjModMatrixEntry`,
  `clmCoord_conjModCLM`, `mem_frakSPw_iff_linfty_matrix`, `mem_frakSIdPw_iff_linfty_matrix`.
* Adjugate-determinant & polynomial Remark (1079–1090): `matrix_isUnit_iff_det_ne_zero`,
  `matrix_inv_eq_inv_det_smul_adjugate`, `adjugateCLM`, `detCLM`,
  `mem_frakSPwCont_iff_adjugate_isBigO`, `mem_frakSIdPwCont_iff_adjugate_isBigO`,
  `mem_frakSPwCont_matrix_iff_adjugate_isBigO`,
  `mem_frakSPwCont_linear_perturb_iff_adjugate_isBigO`,
  `polynomial_isBigO_of_natTrailingDegree_le`, `natTrailingDegree_le_of_polynomial_isBigO`,
  `evalMatrixPoly`, `matrixPolyOfPoly`, `mem_frakSIdPwCont_evalMatrixPoly_iff_natTrailingDegree`,
  `mem_frakSIdPwCont_polyPerturb_iff_natTrailingDegree`.

## Formalization notes
* Countable diagonal interleaving (`lines 1057–1059`): pointwise convergence `∀ n, u n → z` does
  not force `countableInterleaveUnits u` to converge, and even under uniform `Filter.cofinite`
  convergence on `ℕ × ℕ` only `frakSPw φ (countableInterleaveUnits u) ⊆ ⋂ n, frakSPw φ (u n)`
  holds in general; equality holds under a uniform-in-`n` bound
  (`frakSPw_countableInterleaveUnits_eq_iInter`), with boundary witnesses in `Errata.lean`.
* Finite-dimensional / polynomial Remark (`1079–1090`): `frakSPwCont` uses `Filter.limsup < ⊤`
  along `nhdsWithin 0 (Set.Ioi 0)` (no limit assumed), giving an exact equivalence with
  `Asymptotics.IsBigO` on `nhdsWithin 0 (Set.Ioi 0)` for every `φ`.
-/

public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Filtration-Preserving Operator Algebras and Truncated Filtrations -/

section FiltrationAlgebras

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Set of bounded linear operators on `X` leaving every subspace `F i` of an `ℕ`-indexed
filtration invariant. -/
def frakSFilt (F : ℕ → Submodule ℂ X) : Set (X →L[ℂ] X) :=
  {A : X →L[ℂ] X | ∀ i : ℕ, Set.MapsTo A (F i) (F i)}
theorem frakSFilt_def (F : ℕ → Submodule ℂ X) :
    frakSFilt F = {A : X →L[ℂ] X | ∀ i : ℕ, Set.MapsTo A (F i) (F i)} := by rfl
@[simp, grind =] theorem mem_frakSFilt_iff (F : ℕ → Submodule ℂ X) (A : X →L[ℂ] X) :
    A ∈ frakSFilt F ↔ ∀ i : ℕ, Set.MapsTo A (F i) (F i) := by rfl

/-- The set `frakSFilt F` of bounded operators preserving every step `F i` forms a `ℂ`-subalgebra
of `X →L[ℂ] X`. -/
def frakSFiltSubalgebra (F : ℕ → Submodule ℂ X) : Subalgebra ℂ (X →L[ℂ] X) where
  carrier := frakSFilt F
  mul_mem' {A B} hA hB i x hx := hA i (hB i hx)
  one_mem' _ _ hx := hx
  add_mem' {A B} hA hB i x hx := (F i).add_mem (hA i hx) (hB i hx)
  zero_mem' i _ _ := (F i).zero_mem
  algebraMap_mem' c i x hx := by rw [Algebra.algebraMap_eq_smul_one]; exact (F i).smul_mem c hx
@[simp] theorem coe_frakSFiltSubalgebra (F : ℕ → Submodule ℂ X) :
    (frakSFiltSubalgebra F : Set (X →L[ℂ] X)) = frakSFilt F := by rfl
@[simp] theorem mem_frakSFiltSubalgebra (F : ℕ → Submodule ℂ X) (A : X →L[ℂ] X) :
    A ∈ frakSFiltSubalgebra F ↔ A ∈ frakSFilt F := by rfl

/-- Cumulative intersection filtration `i ↦ ⨅ k ≤ i, V k` associated to a sequence of subspaces
`V : ℕ → Submodule ℂ X`. -/
def interFiltration (V : ℕ → Submodule ℂ X) (i : ℕ) : Submodule ℂ X := ⨅ k ≤ i, V k
theorem interFiltration_def (V : ℕ → Submodule ℂ X) :
    interFiltration V = fun i : ℕ ↦ ⨅ k ≤ i, V k := by rfl
@[simp, grind =] theorem interFiltration_apply (V : ℕ → Submodule ℂ X) (i : ℕ) :
    interFiltration V i = ⨅ k ≤ i, V k := by rfl

/-- Membership characterization for `interFiltration V i`. -/
theorem mem_interFiltration_iff (V : ℕ → Submodule ℂ X) (i : ℕ) (x : X) :
    x ∈ interFiltration V i ↔ ∀ k ≤ i, x ∈ V k := by
      simp [interFiltration_apply, Submodule.mem_iInf]

/-- The cumulative intersection filtration `interFiltration V` is antitone. -/
theorem antitone_interFiltration (V : ℕ → Submodule ℂ X) : Antitone (interFiltration V) := by
  intro i j hij x hx; rw [mem_interFiltration_iff] at hx ⊢; exact fun k hk ↦ hx k (hk.trans hij)

/-- At index `0`, `interFiltration V 0` equals `V 0`. -/
theorem interFiltration_zero (V : ℕ → Submodule ℂ X) : interFiltration V 0 = V 0 := by ext x; simp

/-- Stepwise recurrence `interFiltration V (i + 1) = interFiltration V i ⊓ V (i + 1)`. -/
theorem interFiltration_succ (V : ℕ → Submodule ℂ X) (i : ℕ) :
    interFiltration V (i + 1) = interFiltration V i ⊓ V (i + 1) := by
  ext x; simp only [Submodule.mem_inf, mem_interFiltration_iff]
  refine ⟨fun hx ↦ ⟨fun k hk ↦ hx k (Nat.le_succ_of_le hk), hx (i + 1) le_rfl⟩, ?_⟩
  rintro ⟨hxi, hx_succ⟩ k hk
  rcases Nat.of_le_succ hk with hle | rfl
  · exact hxi k hle
  · exact hx_succ

/-- If every subspace `V k` is closed, then every step of `interFiltration V` is closed. -/
theorem isClosed_interFiltration {V : ℕ → Submodule ℂ X}
    (hV : ∀ k : ℕ, IsClosed (V k : Set X)) (i : ℕ) : IsClosed (interFiltration V i : Set X) := by
  have heq : (interFiltration V i : Set X) = ⋂ k ∈ Set.Iic i, (V k : Set X) := by ext x; simp
  rw [heq]; exact isClosed_biInter fun k _ ↦ hV k

/-- Truncation of a filtration `F` at order `n : ℕ∞`, agreeing with `F i` for `(i : ℕ∞) ≤ n` and
vanishing (`⊥`) for `(i : ℕ∞) > n`. -/
def truncFiltration (F : ℕ → Submodule ℂ X) (n : ℕ∞) (i : ℕ) : Submodule ℂ X :=
  if (i : ℕ∞) ≤ n then F i else ⊥
theorem truncFiltration_def (F : ℕ → Submodule ℂ X) (n : ℕ∞) :
    truncFiltration F n = fun i : ℕ ↦ if (i : ℕ∞) ≤ n then F i else ⊥ := by rfl
@[simp, grind =] theorem truncFiltration_apply (F : ℕ → Submodule ℂ X) (n : ℕ∞) (i : ℕ) :
    truncFiltration F n i = if (i : ℕ∞) ≤ n then F i else ⊥ := by rfl

/-- Truncating a filtration at `⊤ : ℕ∞` leaves the filtration unchanged. -/
@[simp] theorem truncFiltration_top (F : ℕ → Submodule ℂ X) : truncFiltration F ⊤ = F := by
  ext i x; simp [truncFiltration_apply]

/-- Every `ℕ∞`-truncation of `F` preserves the initial subspace `F 0` at index `0`. -/
theorem truncFiltration_apply_zero (F : ℕ → Submodule ℂ X) (n : ℕ∞) :
    truncFiltration F n 0 = F 0 := by simp [truncFiltration_apply]

/-- Truncating `F` at `0 : ℕ∞` retains `F 0` at `0` and replaces `F i` by `⊥` for `i > 0`. -/
theorem truncFiltration_zero_apply (F : ℕ → Submodule ℂ X) (i : ℕ) :
    truncFiltration F 0 i = if i = 0 then F 0 else ⊥ := by
  rcases i with _ | i <;> simp [truncFiltration_apply]

/-- Truncating an antitone filtration `F` at any `n : ℕ∞` yields an antitone filtration. -/
theorem antitone_truncFiltration {F : ℕ → Submodule ℂ X} (hF : Antitone F) (n : ℕ∞) :
    Antitone (truncFiltration F n) := by
  intro i j hij; simp only [truncFiltration_apply]; split_ifs with hj hi hi
  · exact hF hij
  · exact absurd ((Nat.cast_le.mpr hij).trans hj) hi
  · exact bot_le
  · exact le_rfl

/-- Kernel filtration `i ↦ ⨅ k ≤ i, ker (p.fullCoeff k)` induced by the Taylor coefficients of an
admissible path `p` to `E₀ : X →L[ℂ] X`. -/
def kerFiltration {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) : ℕ → Submodule ℂ X :=
  interFiltration (fun k ↦ LinearMap.ker (p.fullCoeff k : X →ₗ[ℂ] X))
theorem kerFiltration_def {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) :
    kerFiltration p = interFiltration (fun k ↦ LinearMap.ker (p.fullCoeff k : X →ₗ[ℂ] X)) := by rfl
@[simp, grind =] theorem kerFiltration_apply {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) (i : ℕ) :
    kerFiltration p i = ⨅ k ≤ i, LinearMap.ker (p.fullCoeff k : X →ₗ[ℂ] X) := by rfl

/-- Membership characterization for `kerFiltration p i`: `p.fullCoeff k x = 0` for all `k ≤ i`. -/
theorem mem_kerFiltration_iff {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) (i : ℕ) (x : X) :
    x ∈ kerFiltration p i ↔ ∀ k ≤ i, p.fullCoeff k x = 0 := by simp

/-- The kernel filtration `kerFiltration p` is antitone. -/
theorem antitone_kerFiltration {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) :
    Antitone (kerFiltration p) := antitone_interFiltration _

/-- At index `0`, `kerFiltration p 0` equals `ker E₀`. -/
theorem kerFiltration_zero {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) :
    kerFiltration p 0 = LinearMap.ker (E₀ : X →ₗ[ℂ] X) := by
  rw [kerFiltration_def, interFiltration_zero, AdmissiblePath.fullCoeff_zero]

/-- Stepwise recurrence for `kerFiltration p`. -/
theorem kerFiltration_succ {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) (i : ℕ) :
    kerFiltration p (i + 1) =
      kerFiltration p i ⊓ LinearMap.ker (p.fullCoeff (i + 1) : X →ₗ[ℂ] X) :=
  interFiltration_succ _ i

/-- Every step `kerFiltration p i` in the kernel filtration of an admissible path is closed. -/
theorem isClosed_kerFiltration {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) (i : ℕ) :
    IsClosed (kerFiltration p i : Set X) :=
  isClosed_interFiltration (fun k ↦ isClosed_singleton.preimage (p.fullCoeff k).continuous) i

/-! ### Monotonicity of Truncated Filtrations -/

/-- Higher truncations impose more invariance constraints: for `m ≤ n` in `ℕ∞`,
`frakSFilt (truncFiltration F n) ⊆ frakSFilt (truncFiltration F m)`. -/
theorem frakSFilt_truncFiltration_antitone (F : ℕ → Submodule ℂ X) {m n : ℕ∞} (hmn : m ≤ n) :
    frakSFilt (truncFiltration F n) ⊆ frakSFilt (truncFiltration F m) := by
  intro A hA; rw [mem_frakSFilt_iff] at hA ⊢; intro i x hx
  simp only [truncFiltration_apply] at hx ⊢; split_ifs at hx ⊢ with him
  · have hin : (i : ℕ∞) ≤ n := him.trans hmn; have hAi := hA i
    simp only [truncFiltration_apply, ite_eq_left_iff.mpr fun h ↦ absurd hin h] at hAi
    exact hAi hx
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- Truncating any filtration `F` with `F 0 = ker Z` at `0 : ℕ∞` recovers `frakSKer Z`. -/
theorem frakSFilt_truncFiltration_zero_eq_frakSKer (Z : X →L[ℂ] X) (F : ℕ → Submodule ℂ X)
    (hF0 : F 0 = LinearMap.ker (Z : X →ₗ[ℂ] X)) :
    frakSFilt (truncFiltration F 0) = frakSKer Z := by
  ext A; rw [mem_frakSFilt_iff, mem_frakSKer_iff]; constructor
  · intro hA; simpa [truncFiltration_apply, hF0] using hA 0
  · intro hA i; rcases i with _ | i
    · simpa [truncFiltration_apply, hF0] using hA
    · intro x hx; have hx0 : x = 0 := by simpa [truncFiltration_apply] using hx
      simp [truncFiltration_apply, hx0]

/-- Any filtration `F` starting at `F 0 = ker Z` satisfies `frakSFilt F ⊆ frakSKer Z`. -/
theorem frakSFilt_subset_frakSKer (Z : X →L[ℂ] X) (F : ℕ → Submodule ℂ X)
    (hF0 : F 0 = LinearMap.ker (Z : X →ₗ[ℂ] X)) : frakSFilt F ⊆ frakSKer Z := by
  calc frakSFilt F = frakSFilt (truncFiltration F ⊤) := by rw [truncFiltration_top]
    _ ⊆ frakSFilt (truncFiltration F 0) :=
      frakSFilt_truncFiltration_antitone F (zero_le : (0 : ℕ∞) ≤ ⊤)
    _ = frakSKer Z := frakSFilt_truncFiltration_zero_eq_frakSKer Z F hF0

/-- For any admissible path `p` to `E₀`, `frakSFilt (kerFiltration p) ⊆ frakSKer E₀`. -/
theorem AdmissiblePath.frakSFilt_kerFiltration_subset_frakSKer {E₀ : X →L[ℂ] X}
    (p : AdmissiblePath E₀) : frakSFilt (kerFiltration p) ⊆ frakSKer E₀ :=
  frakSFilt_subset_frakSKer E₀ (kerFiltration p) (kerFiltration_zero p)

/-- Every `ℕ∞`-truncation of `kerFiltration p` has invariant algebra inside `frakSKer E₀`. -/
theorem AdmissiblePath.frakSFilt_truncFiltration_subset_frakSKer {E₀ : X →L[ℂ] X}
    (p : AdmissiblePath E₀) (n : ℕ∞) :
    frakSFilt (truncFiltration (kerFiltration p) n) ⊆ frakSKer E₀ :=
  (frakSFilt_truncFiltration_antitone (kerFiltration p) (zero_le : (0 : ℕ∞) ≤ n)).trans
    (frakSFilt_truncFiltration_zero_eq_frakSKer E₀ (kerFiltration p)
      (kerFiltration_zero p)).subset

end FiltrationAlgebras

/-! ### Vanishing of the Full Kernel Intersection and Truncation Stabilization -/

section KernelIntersection

/-- Along any admissible path `p`, the zeroth Taylor coefficient of `p.e` equals `p.e 0`. -/
theorem AdmissiblePath.coeff_zero_e {V : Type*} [NormedRing V] [NormedAlgebra ℂ V] {z : V}
    (p : AdmissiblePath z) : p.series.coeff 0 = p.e 0 := by
  simpa using p.hasFPowerSeriesAt.coeff_zero 1

/-- The first full Taylor coefficient `p.fullCoeff 1` of an admissible path `p` equals `p.e 0`. -/
theorem AdmissiblePath.fullCoeff_one {V : Type*} [NormedRing V] [NormedAlgebra ℂ V] {z : V}
    (p : AdmissiblePath z) : p.fullCoeff 1 = p.e 0 := p.coeff_zero_e

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For any admissible path `p` to `E₀ : X →L[ℂ] X`, the intersection of the kernels of all Taylor
coefficients `p.fullCoeff k` (`k : ℕ`) is trivial (`⊥`). -/
theorem AdmissiblePath.iInf_ker_fullCoeff_eq_bot {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) :
    (⨅ k : ℕ, LinearMap.ker (p.fullCoeff k : X →ₗ[ℂ] X)) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; rw [Submodule.mem_iInf] at hx
  have hE₀ : E₀ x = 0 := hx 0; have hcoeff : ∀ k : ℕ, (p.series.coeff k) x = 0 := fun k ↦ hx (k + 1)
  have hsum : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      HasSum (fun k : ℕ ↦ p.series k (fun _ : Fin k ↦ t)) (p.e t) := by
    simpa [zero_add] using p.hasFPowerSeriesAt.eventually_hasSum.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht_sum, ht_unit⟩ := (hsum.and p.eventually_isUnit_eval).exists
  let evx : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.apply ℂ X x
  have hevx : HasSum (fun k : ℕ ↦ evx (p.series k (fun _ : Fin k ↦ t))) (p.e t x) :=
    ht_sum.map evx.toLinearMap.toAddMonoidHom evx.continuous
  have hterm : (fun k : ℕ ↦ evx (p.series k (fun _ : Fin k ↦ t))) = fun _ ↦ (0 : X) := by
    ext k; rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    change (t ^ k • p.series.coeff k) x = 0; rw [smul_apply, hcoeff k, smul_zero]
  rw [hterm] at hevx
  have heval : p.eval t x = 0 := by
    rw [AdmissiblePath.eval_apply, add_apply, smul_apply, hE₀, hevx.unique hasSum_zero,
      smul_zero, add_zero]
  let u : (X →L[ℂ] X)ˣ := ht_unit.unit
  have hu : (u : X →L[ℂ] X) = p.eval t := IsUnit.unit_spec ht_unit
  calc x = ((↑u⁻¹ * (u : X →L[ℂ] X)) : X →L[ℂ] X) x := by rw [Units.inv_mul]; rfl
    _ = (↑u⁻¹ : X →L[ℂ] X) (p.eval t x) := by rw [← hu]; rfl
    _ = 0 := by rw [heval, map_zero]

/-- Every admissible path `p` admits some `n : ℕ∞` such that the intersection of
`ker (p.fullCoeff k)` over `(k : ℕ∞) ≤ n` vanishes. -/
theorem AdmissiblePath.exists_enat_biInf_ker_fullCoeff_eq_bot {E₀ : X →L[ℂ] X}
    (p : AdmissiblePath E₀) :
    ∃ n : ℕ∞, (⨅ (k : ℕ) (_ : (k : ℕ∞) ≤ n), LinearMap.ker (p.fullCoeff k : X →ₗ[ℂ] X)) = ⊥ :=
  ⟨⊤, by simp [p.iInf_ker_fullCoeff_eq_bot]⟩

/-- If the intersection of `ker (p.fullCoeff k)` up to finite order `n : ℕ` vanishes, then
`truncFiltration (kerFiltration p) m` coincides with `truncFiltration (kerFiltration p) n` for
all `m : ℕ∞` with `(n : ℕ∞) ≤ m`. -/
theorem AdmissiblePath.truncFiltration_kerFiltration_eq_of_biInf_eq_bot {E₀ : X →L[ℂ] X}
    (p : AdmissiblePath E₀) {n : ℕ}
    (hn : (⨅ k ≤ n, LinearMap.ker (p.fullCoeff k : X →ₗ[ℂ] X)) = ⊥) {m : ℕ∞}
    (hnm : (n : ℕ∞) ≤ m) :
    truncFiltration (kerFiltration p) m = truncFiltration (kerFiltration p) n := by
  ext i : 1; simp only [truncFiltration_apply]; by_cases hin : i ≤ n
  · have hin' : (i : ℕ∞) ≤ (n : ℕ∞) := Nat.cast_le.mpr hin
    simp [hin', hin'.trans hnm]
  · have hni : n ≤ i := Nat.le_of_not_le hin
    have hn' : kerFiltration p n = ⊥ := by rw [kerFiltration_apply]; exact hn
    have hbot : kerFiltration p i = ⊥ := le_bot_iff.mp ((antitone_kerFiltration p hni).trans hn'.le)
    have hnot : ¬ (i : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hin
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    split_ifs with him
    · exact hbot
    · rfl

/-- If `(⨅ k ≤ n, ker (p.fullCoeff k)) = ⊥` for `n : ℕ`, then `frakSFilt` stabilizes at `n` for
all `m : ℕ∞` with `(n : ℕ∞) ≤ m`. -/
theorem AdmissiblePath.frakSFilt_truncFiltration_eq_of_biInf_eq_bot {E₀ : X →L[ℂ] X}
    (p : AdmissiblePath E₀) {n : ℕ}
    (hn : (⨅ k ≤ n, LinearMap.ker (p.fullCoeff k : X →ₗ[ℂ] X)) = ⊥) {m : ℕ∞}
    (hnm : (n : ℕ∞) ≤ m) :
    frakSFilt (truncFiltration (kerFiltration p) m) =
      frakSFilt (truncFiltration (kerFiltration p) n) :=
  congrArg frakSFilt (p.truncFiltration_kerFiltration_eq_of_biInf_eq_bot hn hnm)

/-- Unified `ℕ∞` stabilization: if `(⨅ (k : ℕ) (_ : (k : ℕ∞) ≤ n), ker (p.fullCoeff k)) = ⊥` for
`n : ℕ∞`, then `frakSFilt (truncFiltration (kerFiltration p) m)` equals
`frakSFilt (truncFiltration (kerFiltration p) n)` for all `m ≥ n` in `ℕ∞`. -/
theorem AdmissiblePath.frakSFilt_truncFiltration_eq_of_enat_biInf_eq_bot {E₀ : X →L[ℂ] X}
    (p : AdmissiblePath E₀) {n m : ℕ∞}
    (hn : (⨅ (k : ℕ) (_ : (k : ℕ∞) ≤ n), LinearMap.ker (p.fullCoeff k : X →ₗ[ℂ] X)) = ⊥)
    (hnm : n ≤ m) :
    frakSFilt (truncFiltration (kerFiltration p) m) =
      frakSFilt (truncFiltration (kerFiltration p) n) := by
  cases n with
  | top => rw [top_unique hnm]
  | coe N =>
    exact p.frakSFilt_truncFiltration_eq_of_biInf_eq_bot (by simpa [Nat.cast_le] using hn) hnm

private lemma exists_eq_iInf_of_antitone [FiniteDimensional ℂ X]
    (K : ℕ → Submodule ℂ X) (hK : Antitone K) : ∃ n : ℕ, K n = ⨅ i : ℕ, K i := by
  let S : Set ℕ := Set.range fun i : ℕ ↦ Module.finrank ℂ (K i)
  obtain ⟨d, ⟨n, hn⟩, hmin⟩ := wellFounded_lt.has_min S ⟨Module.finrank ℂ (K 0), 0, rfl⟩
  refine ⟨n, le_antisymm (le_iInf fun j ↦ ?_) (iInf_le K n)⟩
  rcases le_or_gt j n with hjn | hnj
  · exact hK hjn
  · have hle : K j ≤ K n := hK hnj.le; by_contra hnot
    have hlt : K j < K n := lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ le_rfl)
    exact hmin (Module.finrank ℂ (K j)) ⟨j, rfl⟩ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt)

/-- When `X` is finite-dimensional over `ℂ`, there exists a finite index `n : ℕ` at which the
cumulative intersection of Taylor-coefficient kernels `⨅ k ≤ n, ker (p.fullCoeff k)` vanishes. -/
theorem AdmissiblePath.exists_nat_iInf_ker_fullCoeff_eq_bot [FiniteDimensional ℂ X]
    {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) :
    ∃ n : ℕ, (⨅ k ≤ n, LinearMap.ker (p.fullCoeff k : X →ₗ[ℂ] X)) = ⊥ := by
  obtain ⟨n, hn⟩ := exists_eq_iInf_of_antitone (kerFiltration p) (antitone_kerFiltration p)
  refine ⟨n, ?_⟩; rw [← kerFiltration_apply, hn, ← p.iInf_ker_fullCoeff_eq_bot]
  ext x; simp only [Submodule.mem_iInf, mem_kerFiltration_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]; exact ⟨fun h k ↦ h k k le_rfl, fun h _ k _ ↦ h k⟩

end KernelIntersection

/-! ### Analytic Pathwise Boundedness Criterion -/

section BoundednessCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma partialSum_apply_vec {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) (n : ℕ) (t : ℝ)
    (y : X) : (p.series.partialSum n t) y = ∑ k ∈ Finset.range n, t ^ k • (p.series.coeff k) y := by
  rw [FormalMultilinearSeries.partialSum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_apply]

private lemma eventually_norm_e_sub_partialSum_le {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖p.e t - p.series.partialSum n t‖ ≤ C * t ^ n := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (p.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n)
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hpos
  have ht' : ‖p.e t - p.series.partialSum n t‖ ≤ C * t ^ n := by
    simpa [zero_add, Real.norm_of_nonneg (le_of_lt hpos)] using ht
  exact ht'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (le_of_lt hpos) n))

private lemma eventually_norm_eval_le_pow {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) (j : ℕ)
    {x : X} (hE₀ : E₀ x = 0) (hk : ∀ k < j, (p.series.coeff k) x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖p.eval t x‖ ≤ K * t ^ (j + 1) := by
  obtain ⟨C, hC₀, hC⟩ := eventually_norm_e_sub_partialSum_le p j
  refine ⟨C * ‖x‖, mul_nonneg hC₀ (norm_nonneg x), ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with t ht hpos
  have hp0 : (p.series.partialSum j t) x = 0 := by
    rw [partialSum_apply_vec]; exact Finset.sum_eq_zero fun k hk_mem ↦ by
      simp [hk k (Finset.mem_range.mp hk_mem)]
  have he_le : ‖p.e t x‖ ≤ C * ‖x‖ * t ^ j := by
    rw [show p.e t x = (p.e t - p.series.partialSum j t) x by simp [hp0]]
    calc ‖(p.e t - p.series.partialSum j t) x‖
        ≤ ‖p.e t - p.series.partialSum j t‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * t ^ j * ‖x‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg x)
      _ = C * ‖x‖ * t ^ j := by ring
  have heval : p.eval t x = t • p.e t x := by
    rw [AdmissiblePath.eval_apply, add_apply, hE₀, zero_add, smul_apply]
  rw [heval, norm_smul, Real.norm_of_nonneg (le_of_lt hpos)]
  exact (mul_le_mul_of_nonneg_left he_le (le_of_lt hpos)).trans_eq (by rw [pow_succ']; ring)

private lemma eventually_norm_eval_sub_pow_coeff_le {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀)
    (m : ℕ) {y : X} (hE₀ : E₀ y = 0) (hk : ∀ k < m, (p.series.coeff k) y = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖p.eval t y - t ^ (m + 1) • (p.series.coeff m) y‖ ≤ K * t ^ (m + 2) := by
  obtain ⟨C, hC₀, hC⟩ := eventually_norm_e_sub_partialSum_le p (m + 1)
  refine ⟨C * ‖y‖, mul_nonneg hC₀ (norm_nonneg y), ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with t ht hpos
  have hpm : (p.series.partialSum (m + 1) t) y = t ^ m • (p.series.coeff m) y := by
    rw [partialSum_apply_vec, Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk_mem ↦ by simp [hk k (Finset.mem_range.mp hk_mem)], zero_add]
  have he_le : ‖p.e t y - t ^ m • (p.series.coeff m) y‖ ≤ C * ‖y‖ * t ^ (m + 1) := by
    rw [← hpm, ← sub_apply]
    calc ‖(p.e t - p.series.partialSum (m + 1) t) y‖
        ≤ ‖p.e t - p.series.partialSum (m + 1) t‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * t ^ (m + 1) * ‖y‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg y)
      _ = C * ‖y‖ * t ^ (m + 1) := by ring
  have hdiff : p.eval t y - t ^ (m + 1) • (p.series.coeff m) y =
      t • (p.e t y - t ^ m • (p.series.coeff m) y) := by
    rw [AdmissiblePath.eval_apply, add_apply, hE₀, zero_add, smul_apply, smul_sub, smul_smul,
      ← pow_succ']
  rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hpos)]
  exact (mul_le_mul_of_nonneg_left he_le (le_of_lt hpos)).trans_eq (by rw [pow_succ']; ring)

/-- Pathwise boundedness criterion along analytic admissible paths: every operator `A` in
`frakSIdPwCont p.eval` leaves the Taylor-coefficient kernel filtration `kerFiltration p`
invariant. -/
theorem AdmissiblePath.frakSIdPwCont_subset_frakSFilt {E₀ : X →L[ℂ] X} (p : AdmissiblePath E₀) :
    frakSIdPwCont p.eval ⊆ frakSFilt (kerFiltration p) := by
  intro A hA; rw [mem_frakSIdPwCont_iff] at hA; obtain ⟨M, hM⟩ := hA
  have hbound : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ z : X, ‖p.eval t (A z)‖ ≤ (M : ℝ) * ‖p.eval t z‖ := by
    filter_upwards [hM, p.eventually_isUnit_eval] with t ht hunit z
    let u : (X →L[ℂ] X)ˣ := hunit.unit
    have hu : (u : X →L[ℂ] X) = p.eval t := IsUnit.unit_spec hunit
    have hinv_z : (↑u⁻¹ : X →L[ℂ] X) ((u : X →L[ℂ] X) z) = z := by
      change ((↑u⁻¹ * (u : X →L[ℂ] X)) : X →L[ℂ] X) z = z; rw [Units.inv_mul]; rfl
    have hconj : (p.eval t * A * Ring.inverse (p.eval t)) (p.eval t z) = p.eval t (A z) := by
      rw [← hu, Ring.inverse_unit]
      change (u : X →L[ℂ] X) (A ((↑u⁻¹ : X →L[ℂ] X) ((u : X →L[ℂ] X) z))) =
        (u : X →L[ℂ] X) (A z); rw [hinv_z]
    rw [← hconj]; exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (norm_nonneg _))
  rw [mem_frakSFilt_iff]; intro j; induction j with
  | zero =>
    intro x hx; rw [SetLike.mem_coe, kerFiltration_zero, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hx ⊢
    obtain ⟨K₁, _, hK₁⟩ :=
      eventually_norm_eval_le_pow p 0 hx fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖p.eval t (A x)‖ ≤ (M : ℝ) * (K₁ * t) := by
      filter_upwards [hbound, hK₁] with t hbt hKt
      exact (hbt x).trans (mul_le_mul_of_nonneg_left (by simpa using hKt) (NNReal.coe_nonneg M))
    have hlimL : Filter.Tendsto (fun t : ℝ ↦ ‖p.eval t (A x)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ‖E₀ (A x)‖) :=
      continuous_norm.continuousAt.tendsto.comp
        ((ContinuousLinearMap.apply ℂ X (A x)).continuous.continuousAt.tendsto.comp p.tendsto_eval)
    have hlimR : Filter.Tendsto (fun t : ℝ ↦ (M : ℝ) * (K₁ * t))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have ht : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (ht.const_mul K₁).const_mul (M : ℝ)
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hlimL hlimR hle)
  | succ m ih =>
    intro x hx
    have hAxm : A x ∈ kerFiltration p m := ih (antitone_kerFiltration p (Nat.le_succ m) hx)
    rw [SetLike.mem_coe, kerFiltration_succ, Submodule.mem_inf]; refine ⟨hAxm, ?_⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, AdmissiblePath.fullCoeff_succ]
    have hx_ker := (mem_kerFiltration_iff p (m + 1) x).mp hx
    have hAx_ker := (mem_kerFiltration_iff p m (A x)).mp hAxm
    obtain ⟨K₁, _, hK₁⟩ := eventually_norm_eval_le_pow p (m + 1) (hx_ker 0 (Nat.zero_le _))
      fun k hk ↦ hx_ker (k + 1) hk
    obtain ⟨K₂, _, hK₂⟩ := eventually_norm_eval_sub_pow_coeff_le p m (hAx_ker 0 (Nat.zero_le _))
      fun k hk ↦ hAx_ker (k + 1) hk
    have hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖(p.series.coeff m) (A x)‖ ≤ ((M : ℝ) * K₁ + K₂) * t := by
      filter_upwards [hbound, hK₁, hK₂, self_mem_nhdsWithin] with t hbt hKt₁ hKt₂ hpos
      have hpow_pos : 0 < t ^ (m + 1) := pow_pos hpos (m + 1)
      have hmul_le : t ^ (m + 1) * ‖(p.series.coeff m) (A x)‖ ≤
          t ^ (m + 1) * (((M : ℝ) * K₁ + K₂) * t) := by
        have htri : t ^ (m + 1) * ‖(p.series.coeff m) (A x)‖ ≤ ‖p.eval t (A x)‖ +
            ‖p.eval t (A x) - t ^ (m + 1) • (p.series.coeff m) (A x)‖ := by
          have hnorm_pow : ‖t ^ (m + 1) • (p.series.coeff m) (A x)‖ =
              t ^ (m + 1) * ‖(p.series.coeff m) (A x)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hpow_pos.le]
          rw [← hnorm_pow, norm_sub_rev]; exact norm_le_insert' _ _
        calc t ^ (m + 1) * ‖(p.series.coeff m) (A x)‖ ≤ ‖p.eval t (A x)‖ +
              ‖p.eval t (A x) - t ^ (m + 1) • (p.series.coeff m) (A x)‖ := htri
          _ ≤ (M : ℝ) * (K₁ * t ^ (m + 2)) + K₂ * t ^ (m + 2) :=
              add_le_add ((hbt x).trans (mul_le_mul_of_nonneg_left hKt₁ (NNReal.coe_nonneg M))) hKt₂
          _ = t ^ (m + 1) * (((M : ℝ) * K₁ + K₂) * t) := by rw [pow_succ]; ring
      exact le_of_mul_le_mul_left hmul_le hpow_pos
    have hlimR : Filter.Tendsto (fun t : ℝ ↦ ((M : ℝ) * K₁ + K₂) * t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have ht : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht.const_mul ((M : ℝ) * K₁ + K₂)
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlimR hle)

/-! ### Linear Admissible Paths -/

/-- Along a linear admissible path `p` (`t ↦ E₀ + t • p.e 0`), eventual invertibility forces
`ker E₀ ⊓ ker (p.e 0) = ⊥`. -/
theorem AdmissiblePath.IsLinear.ker_inf_ker_e_zero_eq_bot {E₀ : X →L[ℂ] X}
    {p : AdmissiblePath E₀} (hp : p.IsLinear) :
    LinearMap.ker (E₀ : X →ₗ[ℂ] X) ⊓ LinearMap.ker (p.e 0 : X →ₗ[ℂ] X) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x ⟨hx₀, hxe⟩; obtain ⟨t, ht_unit⟩ :=
    p.eventually_isUnit_eval.exists
  have heval : p.eval t x = 0 := by
    rw [AdmissiblePath.eval_apply, hp t, add_apply, smul_apply]
    change E₀ x + t • (p.e 0) x = 0
    rw [show E₀ x = 0 from hx₀, show (p.e 0) x = 0 from hxe, smul_zero, add_zero]
  let u : (X →L[ℂ] X)ˣ := ht_unit.unit
  have hu : (u : X →L[ℂ] X) = p.eval t := IsUnit.unit_spec ht_unit
  calc x = ((↑u⁻¹ * (u : X →L[ℂ] X)) : X →L[ℂ] X) x := by rw [Units.inv_mul]; rfl
    _ = (↑u⁻¹ : X →L[ℂ] X) (p.eval t x) := by rw [← hu]; rfl
    _ = 0 := by rw [heval, map_zero]

/-- Along a linear admissible path `p`, every positive step `kerFiltration p i` (`i > 0`)
vanishes. -/
theorem AdmissiblePath.IsLinear.kerFiltration_eq_bot_of_pos {E₀ : X →L[ℂ] X}
    {p : AdmissiblePath E₀} (hp : p.IsLinear) {i : ℕ} (hi : 0 < i) :
    kerFiltration p i = ⊥ := by
  have h1 : kerFiltration p 1 = ⊥ := by
    rw [kerFiltration_succ p 0, kerFiltration_zero, p.fullCoeff_one]
    exact hp.ker_inf_ker_e_zero_eq_bot
  exact le_bot_iff.mp ((antitone_kerFiltration p (Nat.succ_le_of_lt hi)).trans h1.le)

/-- For a linear admissible path `p` to `E₀`, the filtration-invariant algebra
`frakSFilt (kerFiltration p)` collapses to `frakSKer E₀`. -/
theorem AdmissiblePath.IsLinear.frakSFilt_kerFiltration_eq_frakSKer {E₀ : X →L[ℂ] X}
    {p : AdmissiblePath E₀} (hp : p.IsLinear) :
    frakSFilt (kerFiltration p) = frakSKer E₀ := by
  refine Set.Subset.antisymm p.frakSFilt_kerFiltration_subset_frakSKer ?_
  intro A hA; rw [mem_frakSFilt_iff]; intro i; rcases i with _ | i
  · rw [kerFiltration_zero]; exact hA
  · rw [hp.kerFiltration_eq_bot_of_pos (Nat.succ_pos i)]
    intro x hx; rw [SetLike.mem_coe, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- Along a linear admissible path `p` to `E₀`, pathwise bounded operators preserve `ker E₀`. -/
theorem AdmissiblePath.IsLinear.frakSIdPwCont_subset_frakSKer {E₀ : X →L[ℂ] X}
    {p : AdmissiblePath E₀} (hp : p.IsLinear) : frakSIdPwCont p.eval ⊆ frakSKer E₀ :=
  p.frakSIdPwCont_subset_frakSFilt.trans hp.frakSFilt_kerFiltration_eq_frakSKer.subset

/-! ### Truncation and Kernel Rigidity of Good Paths -/

/-- For any good path `g` to `E₀`, `frakSFilt (kerFiltration g.toAdmissiblePath)` coincides with
`frakSKer E₀`. -/
theorem GoodPath.frakSFilt_kerFiltration_eq_frakSKer {E₀ : X →L[ℂ] X} (g : GoodPath E₀) :
    frakSFilt (kerFiltration g.toAdmissiblePath) = frakSKer E₀ :=
  Set.Subset.antisymm g.toAdmissiblePath.frakSFilt_kerFiltration_subset_frakSKer
    (g.frakSKer_eq_frakSC.subset.trans
      (g.frakSC_subset_frakSIdPwCont.trans g.toAdmissiblePath.frakSIdPwCont_subset_frakSFilt))

/-- For any good path `g` to `E₀`, `frakSC g.cInv E₀` coincides with
`frakSFilt (kerFiltration g.toAdmissiblePath)`. -/
theorem GoodPath.frakSC_eq_frakSFilt_kerFiltration {E₀ : X →L[ℂ] X} (g : GoodPath E₀) :
    frakSC g.cInv E₀ = frakSFilt (kerFiltration g.toAdmissiblePath) :=
  g.frakSKer_eq_frakSC.symm.trans g.frakSFilt_kerFiltration_eq_frakSKer.symm

/-- Full equality chain for a good path `g` to `E₀`:
`frakSIdPwCont g.eval = frakSC g.cInv E₀ = frakSFilt (kerFiltration g.toAdmissiblePath) =
frakSKer E₀`. -/
theorem GoodPath.frakSIdPwCont_eq_frakSFilt_chain {E₀ : X →L[ℂ] X} (g : GoodPath E₀) :
    frakSIdPwCont g.eval = frakSC g.cInv E₀ ∧
      frakSC g.cInv E₀ = frakSFilt (kerFiltration g.toAdmissiblePath) ∧
      frakSFilt (kerFiltration g.toAdmissiblePath) = frakSKer E₀ :=
  ⟨g.frakSC_eq_frakSIdPwCont.symm,
    g.frakSC_eq_frakSFilt_kerFiltration, g.frakSFilt_kerFiltration_eq_frakSKer⟩

/-- For any good path `g` to `E₀` and every truncation order `n : ℕ∞`,
`frakSFilt (truncFiltration (kerFiltration g.toAdmissiblePath) n) = frakSKer E₀`. -/
theorem GoodPath.frakSFilt_truncFiltration_eq_frakSKer {E₀ : X →L[ℂ] X} (g : GoodPath E₀)
    (n : ℕ∞) :
    frakSFilt (truncFiltration (kerFiltration g.toAdmissiblePath) n) = frakSKer E₀ := by
  refine Set.Subset.antisymm (g.toAdmissiblePath.frakSFilt_truncFiltration_subset_frakSKer n) ?_
  calc frakSKer E₀ = frakSFilt (kerFiltration g.toAdmissiblePath) :=
        g.frakSFilt_kerFiltration_eq_frakSKer.symm
    _ = frakSFilt (truncFiltration (kerFiltration g.toAdmissiblePath) ⊤) := by
        rw [truncFiltration_top]
    _ ⊆ frakSFilt (truncFiltration (kerFiltration g.toAdmissiblePath) n) :=
        frakSFilt_truncFiltration_antitone _ le_top

/-- Truncation rigidity of good paths: for any good path `g` to `E₀` and all `m n : ℕ∞`,
`frakSFilt (truncFiltration (kerFiltration g.toAdmissiblePath) n)` equals
`frakSFilt (truncFiltration (kerFiltration g.toAdmissiblePath) m)`. -/
theorem GoodPath.frakSFilt_truncFiltration_eq {E₀ : X →L[ℂ] X} (g : GoodPath E₀) (m n : ℕ∞) :
    frakSFilt (truncFiltration (kerFiltration g.toAdmissiblePath) n) =
      frakSFilt (truncFiltration (kerFiltration g.toAdmissiblePath) m) :=
  (g.frakSFilt_truncFiltration_eq_frakSKer n).trans (g.frakSFilt_truncFiltration_eq_frakSKer m).symm

/-- Subspace invariance dichotomy: if every bounded operator on `X` preserving `U` also preserves
`U ⊓ W`, then either `U ≤ W` or `U ⊓ W = ⊥`. -/
theorem le_or_inf_eq_bot_of_mapsTo_imp_mapsTo_inf {U W : Submodule ℂ X}
    (h : ∀ A : X →L[ℂ] X, Set.MapsTo A U U → Set.MapsTo A (U ⊓ W : Submodule ℂ X)
      (U ⊓ W : Submodule ℂ X)) : U ≤ W ∨ U ⊓ W = ⊥ := by
  by_contra! hnot; obtain ⟨hne, hbot⟩ := hnot
  obtain ⟨u, huU, huW⟩ : ∃ u ∈ U, u ∉ W := IsConcreteLE.not_le_iff_exists.mp hne
  have hex_v : ∃ v ∈ (U ⊓ W : Submodule ℂ X), v ≠ 0 := by
    by_contra! hall; exact hbot ((Submodule.eq_bot_iff (U ⊓ W)).mpr hall)
  obtain ⟨v, hvUW, hv0⟩ := hex_v; have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  obtain ⟨g, -, hgv⟩ := exists_dual_vector (𝕜 := ℂ) v hv_norm
  have hgv_ne : g v ≠ 0 := by rw [hgv]; exact Complex.ofReal_ne_zero.mpr hv_norm
  let w : X := (g v)⁻¹ • u; let A : X →L[ℂ] X := g.smulRight w
  have hAv : A v ∈ (U ⊓ W : Submodule ℂ X) := h A (fun x _ ↦ U.smul_mem (g x) (U.smul_mem _ huU))
    hvUW
  have hAv_eq : A v = u := by
    change g v • ((g v)⁻¹ • u) = u; rw [smul_smul, mul_inv_cancel₀ hgv_ne, one_smul]
  rw [hAv_eq] at hAv; exact huW hAv.2

/-- Sharp order-`1` kernel rigidity of good paths: for any good path `g` to `E₀`,
`ker E₀ ⊓ ker (g.fullCoeff 1) = ⊥`. -/
theorem GoodPath.ker_inf_ker_fullCoeff_one_eq_bot {E₀ : X →L[ℂ] X} (g : GoodPath E₀) :
    LinearMap.ker (E₀ : X →ₗ[ℂ] X) ⊓ LinearMap.ker (g.fullCoeff 1 : X →ₗ[ℂ] X) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x ⟨hx₀, hx₁⟩
  have he₀ : g.e 0 x = 0 := by rw [← g.coeff_zero_e]; exact hx₁
  have hid := congrArg (fun T : X →L[ℂ] X ↦ T x) g.c_zero_mul_add_mul_e_zero
  change g.c 0 (E₀ x) + g.cInv (g.e 0 x) = x at hid
  rw [show E₀ x = 0 from hx₀, he₀, map_zero, map_zero, add_zero] at hid; exact hid.symm

/-- Along any good path `g` to `E₀`, `kerFiltration g.toAdmissiblePath i = ⊥` for all `i > 0`. -/
theorem GoodPath.kerFiltration_eq_bot_of_pos {E₀ : X →L[ℂ] X} (g : GoodPath E₀) {i : ℕ}
    (hi : 0 < i) : kerFiltration g.toAdmissiblePath i = ⊥ := by
  have h1 : kerFiltration g.toAdmissiblePath 1 = ⊥ := by
    rw [kerFiltration_succ g.toAdmissiblePath 0, kerFiltration_zero]
    exact g.ker_inf_ker_fullCoeff_one_eq_bot
  exact le_bot_iff.mp
    ((antitone_kerFiltration g.toAdmissiblePath (Nat.succ_le_of_lt hi)).trans h1.le)

/-- Kernel-intersection rigidity of good paths: for any good path `g` to `E₀`, there exists
`n > 0` with `ker E₀ ≤ ker (g.fullCoeff m)` for `m < n` and `ker E₀ ⊓ ker (g.fullCoeff n) = ⊥`. -/
theorem GoodPath.exists_ker_rigidity {E₀ : X →L[ℂ] X} (g : GoodPath E₀) : ∃ n > 0,
    (∀ m < n, LinearMap.ker (E₀ : X →ₗ[ℂ] X) ≤ LinearMap.ker (g.fullCoeff m : X →ₗ[ℂ] X)) ∧
    LinearMap.ker (E₀ : X →ₗ[ℂ] X) ⊓ LinearMap.ker (g.fullCoeff n : X →ₗ[ℂ] X) = ⊥ := by
  refine ⟨1, zero_lt_one, fun m hm ↦ ?_, g.ker_inf_ker_fullCoeff_one_eq_bot⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; exact le_rfl

end BoundednessCriterion

/-! ### Pathwise Interleaving, Intertwining, and Conjugation-Modifier Operators -/

section InterleaveUnits

variable {V : Type*} [Monoid V]

/-- Parity-interleaved sequence of units `(u₁ 0, u₂ 0, u₁ 1, u₂ 1, ...)` formed from two unit
sequences `u₁ u₂ : ℕ → Vˣ`. -/
def interleaveUnits (u₁ u₂ : ℕ → Vˣ) (k : ℕ) : Vˣ := if Even k then u₁ (k / 2) else u₂ (k / 2)
theorem interleaveUnits_def (u₁ u₂ : ℕ → Vˣ) :
    interleaveUnits u₁ u₂ = fun k : ℕ ↦ if Even k then u₁ (k / 2) else u₂ (k / 2) := by rfl
@[simp, grind =] theorem interleaveUnits_apply (u₁ u₂ : ℕ → Vˣ) (k : ℕ) :
    interleaveUnits u₁ u₂ k = if Even k then u₁ (k / 2) else u₂ (k / 2) := by rfl

/-- Evaluation of `interleaveUnits u₁ u₂` at even indices `2 * m`. -/
theorem interleaveUnits_two_mul (u₁ u₂ : ℕ → Vˣ) (m : ℕ) :
    interleaveUnits u₁ u₂ (2 * m) = u₁ m := by simp [interleaveUnits_apply]

/-- Evaluation of `interleaveUnits u₁ u₂` at odd indices `2 * m + 1`. -/
theorem interleaveUnits_two_mul_add_one (u₁ u₂ : ℕ → Vˣ) (m : ℕ) :
    interleaveUnits u₁ u₂ (2 * m + 1) = u₂ m := by
  have hodd : ¬ Even (2 * m + 1) := by simp
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [interleaveUnits_apply, hodd, hdiv]

/-- Intertwining identity `u * a = b * u` for a unit `u : Vˣ` implies `u * a * u⁻¹ = b`. -/
theorem conj_eq_of_unit_mul_eq (u : Vˣ) {a b : V} (h : (u : V) * a = b * (u : V)) :
    (u : V) * a * ↑u⁻¹ = b := by rw [h, mul_assoc, Units.mul_inv, mul_one]

end InterleaveUnits

section DiscretePathwiseRemarks

/-- If two unit sequences `u₁` and `u₂` both converge to `z : V`, then `interleaveUnits u₁ u₂`
converges to `z`. -/
theorem tendsto_interleaveUnits {V : Type*} [Monoid V] [TopologicalSpace V] {z : V}
    {u₁ u₂ : ℕ → Vˣ} (hu₁ : Filter.Tendsto (fun k ↦ (u₁ k : V)) Filter.atTop (𝓝 z))
    (hu₂ : Filter.Tendsto (fun k ↦ (u₂ k : V)) Filter.atTop (𝓝 z)) :
    Filter.Tendsto (fun k ↦ (interleaveUnits u₁ u₂ k : V)) Filter.atTop (𝓝 z) := by
  rw [Filter.tendsto_atTop'] at hu₁ hu₂ ⊢; intro s hs
  obtain ⟨N₁, hN₁⟩ := hu₁ s hs; obtain ⟨N₂, hN₂⟩ := hu₂ s hs
  refine ⟨2 * max N₁ N₂, fun k hk ↦ ?_⟩; simp only [interleaveUnits_apply]
  split_ifs with heven
  · exact hN₁ (k / 2) (by have := le_max_left N₁ N₂; omega)
  · exact hN₂ (k / 2) (by have := le_max_right N₁ N₂; omega)

variable {V Y : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Pathwise boundedness along `interleaveUnits u₁ u₂` equals the intersection of pathwise
boundedness along `u₁` and `u₂`. -/
theorem frakSPw_interleaveUnits (φ : V →L[ℂ] Y) (u₁ u₂ : ℕ → Vˣ) :
    frakSPw φ (interleaveUnits u₁ u₂) = frakSPw φ u₁ ∩ frakSPw φ u₂ := by
  ext a; simp only [Set.mem_inter_iff, mem_frakSPw_iff]; constructor
  · rintro ⟨M, hM⟩; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hM
    refine ⟨⟨M, Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩⟩,
      ⟨M, Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩⟩⟩
    · have h1 := hN (2 * m) (by omega); rwa [interleaveUnits_two_mul] at h1
    · have h2 := hN (2 * m + 1) (by omega); rwa [interleaveUnits_two_mul_add_one] at h2
  · rintro ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hM₁
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hM₂
    refine ⟨max M₁ M₂, Filter.eventually_atTop.mpr ⟨2 * max N₁ N₂, fun k hk ↦ ?_⟩⟩
    by_cases heven : Even k
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven; rw [interleaveUnits_two_mul]
      exact (hN₁ m (by have := le_max_left N₁ N₂; omega)).trans (le_max_left M₁ M₂)
    · have hodd : k = 2 * (k / 2) + 1 := by
        obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp heven; omega
      rw [hodd, interleaveUnits_two_mul_add_one]
      exact (hN₂ (k / 2) (by have := le_max_right N₁ N₂; omega)).trans (le_max_right M₁ M₂)

/-- Unmodified pathwise boundedness along `interleaveUnits u₁ u₂` equals
`frakSIdPw u₁ ∩ frakSIdPw u₂`. -/
theorem frakSIdPw_interleaveUnits (u₁ u₂ : ℕ → Vˣ) :
    frakSIdPw (interleaveUnits u₁ u₂) = frakSIdPw u₁ ∩ frakSIdPw u₂ :=
  frakSPw_interleaveUnits (.id ℂ V) u₁ u₂

/-- Eventual intertwining `(u k : V) * a = b * (u k : V)` with a fixed element `b : V` implies
membership `a ∈ frakSPw φ u`. -/
theorem mem_frakSPw_of_eventually_intertwine (φ : V →L[ℂ] Y) (u : ℕ → Vˣ) {a b : V}
    (h : ∀ᶠ k in Filter.atTop, (u k : V) * a = b * (u k : V)) : a ∈ frakSPw φ u := by
  rw [mem_frakSPw_iff]; exact ⟨‖φ b‖₊, h.mono fun k hk ↦ by rw [conj_eq_of_unit_mul_eq (u k) hk]⟩

/-- Pointwise intertwining `∀ k, (u k : V) * a = b * (u k : V)` implies `a ∈ frakSPw φ u`. -/
theorem mem_frakSPw_of_intertwine (φ : V →L[ℂ] Y) (u : ℕ → Vˣ) {a b : V}
    (h : ∀ k : ℕ, (u k : V) * a = b * (u k : V)) : a ∈ frakSPw φ u :=
  mem_frakSPw_of_eventually_intertwine φ u (Filter.Eventually.of_forall h)

/-- Unmodified intertwining criterion: if `(u k : V) * a = b * (u k : V)` for all `k`, then
`a ∈ frakSIdPw u`. -/
theorem mem_frakSIdPw_of_intertwine (u : ℕ → Vˣ) {a b : V}
    (h : ∀ k : ℕ, (u k : V) * a = b * (u k : V)) : a ∈ frakSIdPw u :=
  mem_frakSPw_of_intertwine (.id ℂ V) u h

/-- Bounded linear conjugation-modifier operator `Ω_{φ, u} : V →L[ℂ] Y` mapping `a` to
`φ ((u : V) * a * ↑u⁻¹)`. -/
def conjModCLM (φ : V →L[ℂ] Y) (u : Vˣ) : V →L[ℂ] Y :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ φ ((u : V) * a * ↑u⁻¹)
      map_add' := fun a b ↦ by rw [mul_add, add_mul, map_add]
      map_smul' := fun c a ↦ by rw [mul_smul_comm, smul_mul_assoc, map_smul]; rfl }
    (‖φ‖ * ‖(u : V)‖ * ‖(↑u⁻¹ : V)‖)
    (fun a ↦ by
      calc ‖φ ((u : V) * a * ↑u⁻¹)‖ ≤ ‖φ‖ * ‖(u : V) * a * ↑u⁻¹‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖(u : V) * a‖ * ‖(↑u⁻¹ : V)‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg φ)
        _ ≤ ‖φ‖ * ((‖(u : V)‖ * ‖a‖) * ‖(↑u⁻¹ : V)‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg φ)
        _ = ‖φ‖ * ‖(u : V)‖ * ‖(↑u⁻¹ : V)‖ * ‖a‖ := by ring)
theorem coe_conjModCLM (φ : V →L[ℂ] Y) (u : Vˣ) :
    (conjModCLM φ u : V → Y) = fun a ↦ φ ((u : V) * a * ↑u⁻¹) := by rfl
@[simp, grind =] theorem conjModCLM_apply (φ : V →L[ℂ] Y) (u : Vˣ) (a : V) :
    conjModCLM φ u a = φ ((u : V) * a * ↑u⁻¹) := by rfl

/-- Characterization of `frakSPw φ u` as the pointwise eventually bounded domain of the operator
sequence `k ↦ conjModCLM φ (u k)`. -/
theorem mem_frakSPw_iff_conjModCLM (φ : V →L[ℂ] Y) (u : ℕ → Vˣ) (a : V) :
    a ∈ frakSPw φ u ↔ ∃ M : ℝ≥0, ∀ᶠ k in Filter.atTop, ‖conjModCLM φ (u k) a‖₊ ≤ M := by
  simp [mem_frakSPw_iff]

end DiscretePathwiseRemarks

/-! ### Countable Diagonal Interleaving of Paths -/

section CountableInterleave

/-- Cantor diagonal index sending `(n, k)` to its 0-based position in `(0,0), (0,1), (1,0), ...`. -/
@[expose] def diagIndex (n k : ℕ) : ℕ := (n + k) * (n + k + 1) / 2 + n
theorem diagIndex_def (n k : ℕ) : diagIndex n k = (n + k) * (n + k + 1) / 2 + n := rfl

private lemma two_mul_tri (s : ℕ) : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd

private lemma tri_succ_eq (s : ℕ) : (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + (s + 1) := by
  have h1 := two_mul_tri s; have h2 := two_mul_tri (s + 1)
  have hmul : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by ring
  omega

private lemma diagSum_sq_bound (m : ℕ) :
    let s := (Nat.sqrt (8 * m + 1) - 1) / 2
    s * (s + 1) / 2 ≤ m ∧ m < (s + 1) * (s + 2) / 2 := by
  intro s; let r := Nat.sqrt (8 * m + 1)
  have hr1 : r * r ≤ 8 * m + 1 := Nat.sqrt_le _
  have hr2 : 8 * m + 1 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have hr_pos : 1 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hlo : 2 * s + 1 ≤ r := by dsimp [s, r]; omega
  have hhi : r ≤ 2 * s + 2 := by dsimp [s, r]; omega
  have hsq1 := Nat.mul_le_mul hlo hlo
  have hsq2 : (r + 1) * (r + 1) ≤ (2 * s + 3) * (2 * s + 3) := Nat.mul_le_mul (by omega) (by omega)
  have hle2 : s * (s + 1) ≤ 2 * m := by nlinarith
  have hlt2 : 2 * m < (s + 1) * (s + 2) := by nlinarith
  have h1 := two_mul_tri s; have h2 := two_mul_tri (s + 1)
  have hmul : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by ring
  omega

/-- Inverse Cantor diagonal map sending `m : ℕ` to `(n, k)` in `(0,0), (0,1), (1,0), ...`. -/
@[expose] def diagPair (m : ℕ) : ℕ × ℕ :=
  let s := (Nat.sqrt (8 * m + 1) - 1) / 2; let n := m - s * (s + 1) / 2; (n, s - n)
theorem diagPair_def : diagPair = fun m : ℕ ↦
    let s := (Nat.sqrt (8 * m + 1) - 1) / 2; let n := m - s * (s + 1) / 2; (n, s - n) := rfl

private lemma diagPair_fst_add_snd (m : ℕ) :
    (diagPair m).1 + (diagPair m).2 = (Nat.sqrt (8 * m + 1) - 1) / 2 := by
  have ⟨h1, h2⟩ := diagSum_sq_bound m; rw [tri_succ_eq] at h2; dsimp [diagPair]; omega

/-- Left/right inverse identity `diagPair (diagIndex n k) = (n, k)`. -/
@[simp, grind =] theorem diagPair_diagIndex (n k : ℕ) : diagPair (diagIndex n k) = (n, k) := by
  let m := diagIndex n k; let s := (Nat.sqrt (8 * m + 1) - 1) / 2
  have hm_ge : (n + k) * (n + k + 1) / 2 ≤ m := Nat.le_add_right _ _
  have hm_lt : m < (n + k + 1) * (n + k + 2) / 2 := by
    rw [tri_succ_eq]; change _ + n < _ + (n + k + 1); omega
  have ⟨hs1, hs2⟩ := diagSum_sq_bound m
  have htri : ∀ a b : ℕ, a < b → (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 := fun a b hab ↦
    Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))
  have hs_le : s ≤ n + k := by_contra fun h ↦
    absurd ((htri (n + k) s (Nat.lt_of_not_le h)).trans hs1) (Nat.not_le_of_gt hm_lt)
  have hs_ge : n + k ≤ s := by_contra fun h ↦
    absurd (hm_ge.trans_lt (hs2.trans_le (htri s (n + k) (Nat.lt_of_not_le h)))) (lt_irrefl _)
  ext <;> dsimp [diagPair] <;> rw [show (Nat.sqrt (8 * m + 1) - 1) / 2 = n + k from
    le_antisymm hs_le hs_ge] <;> dsimp only [m, diagIndex] <;> omega

/-- Inverse identity `diagIndex (diagPair m).1 (diagPair m).2 = m`. -/
@[simp, grind =] theorem diagIndex_diagPair (m : ℕ) :
    diagIndex (diagPair m).1 (diagPair m).2 = m := by
  have ⟨h1, _⟩ :=
    diagSum_sq_bound m; rw [diagIndex, diagPair_fst_add_snd m]; dsimp [diagPair]; omega

theorem diagPair_injective : Function.Injective diagPair := fun _ _ hab ↦ by
  simpa using congrArg (fun p : ℕ × ℕ ↦ diagIndex p.1 p.2) hab
theorem diagPair_surjective : Function.Surjective diagPair :=
  fun p ↦ ⟨diagIndex p.1 p.2, diagPair_diagIndex p.1 p.2⟩
theorem tendsto_diagPair_cofinite : Filter.Tendsto diagPair Filter.atTop Filter.cofinite :=
  Nat.cofinite_eq_atTop ▸ diagPair_injective.tendsto_cofinite

/-- Countable diagonal interleaving of `u : ℕ → ℕ → Vˣ` in Cantor diagonal order `diagPair k`. -/
@[expose] def countableInterleaveUnits {V : Type*} [Monoid V] (u : ℕ → ℕ → Vˣ) (k : ℕ) : Vˣ :=
  u (diagPair k).1 (diagPair k).2
theorem countableInterleaveUnits_def {V : Type*} [Monoid V] (u : ℕ → ℕ → Vˣ) :
    countableInterleaveUnits u = fun k : ℕ ↦ u (diagPair k).1 (diagPair k).2 := rfl
@[simp, grind =] theorem countableInterleaveUnits_apply {V : Type*} [Monoid V]
    (u : ℕ → ℕ → Vˣ) (k : ℕ) : countableInterleaveUnits u k = u (diagPair k).1 (diagPair k).2 := rfl
theorem countableInterleaveUnits_diagIndex {V : Type*} [Monoid V] (u : ℕ → ℕ → Vˣ)
    (n k : ℕ) : countableInterleaveUnits u (diagIndex n k) = u n k := by
  rw [countableInterleaveUnits_apply, diagPair_diagIndex]

private lemma eventually_cofinite_add_ge {p : ℕ × ℕ → Prop} (N : ℕ)
    (hN : ∀ n k : ℕ, N ≤ n + k → p (n, k)) : ∀ᶠ q : ℕ × ℕ in Filter.cofinite, p q := by
  rw [Filter.eventually_cofinite]
  refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun q hq ↦ ?_
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
    Set.mem_ofPred_eq] at hq ⊢
  exact by_contra fun hn ↦ hq (hN q.1 q.2 (by omega))

/-- Cofinite limit of `(u p.1 p.2 : V)` in metric `ε`-`N` anti-diagonal form. -/
theorem tendsto_units_cofinite_iff_add {V : Type*} [Monoid V] [PseudoMetricSpace V] {z : V}
    (u : ℕ → ℕ → Vˣ) : Filter.Tendsto (fun p : ℕ × ℕ ↦ (u p.1 p.2 : V)) Filter.cofinite (𝓝 z) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n k : ℕ, N ≤ n + k → dist (u n k : V) z < ε := by
  rw [Metric.tendsto_nhds]; refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := ((Filter.mem_cofinite.mp (h ε hε)).image fun p : ℕ × ℕ ↦ p.1 + p.2).bddAbove
    exact ⟨M + 1, fun n k hnk ↦ by_contra fun hn ↦
      Nat.not_succ_le_self M (hnk.trans (hM ⟨(n, k), hn, rfl⟩))⟩
  · obtain ⟨N, hN⟩ := h ε hε; exact eventually_cofinite_add_ge N hN

/-- Under uniform convergence along `Filter.cofinite`, `countableInterleaveUnits u` → `z`. -/
theorem tendsto_countableInterleaveUnits {V : Type*} [Monoid V] [TopologicalSpace V] {z : V}
    {u : ℕ → ℕ → Vˣ} (hu : Filter.Tendsto (fun p : ℕ × ℕ ↦ (u p.1 p.2 : V)) Filter.cofinite (𝓝 z)) :
    Filter.Tendsto (fun k ↦ (countableInterleaveUnits u k : V)) Filter.atTop (𝓝 z) :=
  hu.comp tendsto_diagPair_cofinite

/-- Metric `ε`-`N` form of `tendsto_countableInterleaveUnits`. -/
theorem tendsto_countableInterleaveUnits_of_forall_add {V : Type*} [Monoid V] [PseudoMetricSpace V]
    {z : V} {u : ℕ → ℕ → Vˣ}
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ n k : ℕ, N ≤ n + k → dist (u n k : V) z < ε) :
    Filter.Tendsto (fun k ↦ (countableInterleaveUnits u k : V)) Filter.atTop (𝓝 z) :=
  tendsto_countableInterleaveUnits ((tendsto_units_cofinite_iff_add u).mpr hu)

section CountableInterleaveAlgebras
variable {V Y : Type*} [NormedRing V] [NormedAlgebra ℂ V] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Sharp inclusion `frakSPw φ (countableInterleaveUnits u) ⊆ ⋂ n, frakSPw φ (u n)`. -/
theorem frakSPw_countableInterleaveUnits_subset (φ : V →L[ℂ] Y) (u : ℕ → ℕ → Vˣ) :
    frakSPw φ (countableInterleaveUnits u) ⊆ ⋂ n : ℕ, frakSPw φ (u n) := by
  intro a ha; obtain ⟨M, hM⟩ := (mem_frakSPw_iff φ _ a).mp ha
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hM
  refine Set.mem_iInter.mpr fun n ↦ (mem_frakSPw_iff φ (u n) a).mpr
    ⟨M, Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩⟩
  have htri : k ≤ diagIndex n k := by
    rcases Nat.eq_zero_or_pos (n + k) with hz | hp
    · simp [diagIndex]; omega
    · have h1 := two_mul_tri (n + k)
      have hmul : 2 * (n + k) ≤ (n + k) * (n + k + 1) :=
        (Nat.mul_comm 2 (n + k)).symm ▸ Nat.mul_le_mul_left (n + k) (by omega)
      rw [diagIndex]; omega
  simpa using hK₀ (diagIndex n k) (hk.trans htri)

theorem frakSIdPw_countableInterleaveUnits_subset (u : ℕ → ℕ → Vˣ) :
    frakSIdPw (countableInterleaveUnits u) ⊆ ⋂ n : ℕ, frakSIdPw (u n) :=
  frakSPw_countableInterleaveUnits_subset (.id ℂ V) u

/-- Cofinite characterization of `frakSPw φ (countableInterleaveUnits u)`. -/
theorem mem_frakSPw_countableInterleaveUnits_iff (φ : V →L[ℂ] Y) (u : ℕ → ℕ → Vˣ) (a : V) :
    a ∈ frakSPw φ (countableInterleaveUnits u) ↔ ∃ M : ℝ≥0, ∀ᶠ p : ℕ × ℕ in Filter.cofinite,
        ‖φ ((u p.1 p.2 : V) * a * ↑(u p.1 p.2)⁻¹)‖₊ ≤ M := by
  rw [mem_frakSPw_iff]
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun ⟨M, hM⟩ ↦ ⟨M, tendsto_diagPair_cofinite.eventually hM⟩⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hM
  refine ⟨M, Filter.eventually_cofinite.mpr (((Finset.range K₀).finite_toSet.image
    diagPair).subset fun p hp ↦ ⟨diagIndex p.1 p.2, ?_, diagPair_diagIndex p.1 p.2⟩)⟩
  simp only [Finset.mem_coe, Finset.mem_range]
  exact by_contra fun hge ↦ hp (by simpa using hK₀ (diagIndex p.1 p.2) (Nat.le_of_not_lt hge))

/-- Pointwise equality `a ∈ frakSPw φ (countableInterleaveUnits u) ↔ a ∈ ⋂ n, frakSPw φ (u n)`
under a uniform anti-diagonal bound. -/
theorem mem_frakSPw_countableInterleaveUnits_iff_mem_iInter_of_uniform
    (φ : V →L[ℂ] Y) (u : ℕ → ℕ → Vˣ) (a : V)
    (hunif : (∀ n : ℕ, a ∈ frakSPw φ (u n)) → ∃ M : ℝ≥0, ∃ N : ℕ, ∀ n k : ℕ, N ≤ n + k →
        ‖φ ((u n k : V) * a * ↑(u n k)⁻¹)‖₊ ≤ M) :
    a ∈ frakSPw φ (countableInterleaveUnits u) ↔ a ∈ ⋂ n : ℕ, frakSPw φ (u n) := by
  refine ⟨fun ha ↦ frakSPw_countableInterleaveUnits_subset φ u ha, fun ha ↦ ?_⟩
  obtain ⟨M, N, hMN⟩ := hunif (Set.mem_iInter.mp ha); rw [mem_frakSPw_countableInterleaveUnits_iff]
  exact ⟨M, eventually_cofinite_add_ge N hMN⟩

/-- Uniformly bounded equality `frakSPw φ (countableInterleaveUnits u) = ⋂ n, frakSPw φ (u n)`. -/
theorem frakSPw_countableInterleaveUnits_eq_iInter (φ : V →L[ℂ] Y) (u : ℕ → ℕ → Vˣ)
    (hunif : ∀ a ∈ ⋂ n : ℕ, frakSPw φ (u n), ∃ M : ℝ≥0, ∃ N : ℕ, ∀ n k : ℕ, N ≤ n + k →
        ‖φ ((u n k : V) * a * ↑(u n k)⁻¹)‖₊ ≤ M) :
    frakSPw φ (countableInterleaveUnits u) = ⋂ n : ℕ, frakSPw φ (u n) :=
  Set.ext fun a ↦ mem_frakSPw_countableInterleaveUnits_iff_mem_iInter_of_uniform φ u a
    fun h ↦ hunif a (Set.mem_iInter.mpr h)

end CountableInterleaveAlgebras
end CountableInterleave

/-! ### Finite-Dimensional `n² × n²` Matrix-Entry `L^∞` Criterion -/
section FiniteDimMatrixCriterion

/-- Elementary matrix operator `E_{i, j}` on `EuclideanSpace ℂ (Fin n)`. -/
@[expose] def elemMatrixCLM (n : ℕ) (i j : Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.single i j (1 : ℂ))
theorem elemMatrixCLM_def (n : ℕ) (i j : Fin n) : elemMatrixCLM n i j =
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.single i j (1 : ℂ)) := rfl
@[simp, grind =] theorem elemMatrixCLM_apply {n : ℕ} (i j : Fin n) (v : EuclideanSpace ℂ (Fin n)) :
    elemMatrixCLM n i j v =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (Matrix.single i j (1 : ℂ)) v := rfl

/-- Coordinate `(i, j)` of `A : End(EuclideanSpace ℂ (Fin n))` in `{elemMatrixCLM n i j}`. -/
@[expose] def clmCoord {n : ℕ} (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (p : Fin n × Fin n) : ℂ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm A p.1 p.2
theorem clmCoord_def {n : ℕ} (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    clmCoord A = fun p : Fin n × Fin n ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm A p.1 p.2 := rfl
@[simp, grind =] theorem clmCoord_apply {n : ℕ}
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (p : Fin n × Fin n) :
    clmCoord A p = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm A p.1 p.2 := rfl

/-- Coordinate expansion of `A` in `{elemMatrixCLM n j.1 j.2}`. -/
theorem eq_sum_clmCoord_smul_elemMatrixCLM {n : ℕ}
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    A = ∑ j : Fin n × Fin n, clmCoord A j • elemMatrixCLM n j.1 j.2 := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  calc A = e (e.symm A) := (e.apply_symm_apply A).symm
    _ = e (∑ i : Fin n, ∑ j : Fin n, e.symm A i j • Matrix.single i j (1 : ℂ)) := by
        congr 1; conv_lhs => rw [Matrix.matrix_eq_sum_single (e.symm A)]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
    _ = ∑ i : Fin n, ∑ j : Fin n, e.symm A i j • elemMatrixCLM n i j := by
        simp only [map_sum, map_smul]; rfl
    _ = ∑ j : Fin n × Fin n, clmCoord A j • elemMatrixCLM n j.1 j.2 := by
        rw [← Fintype.sum_prod_type']; rfl

/-- Matrix entry `ω_{i, j}` of `conjModCLM φ u` in `{elemMatrixCLM n j.1 j.2}`. -/
@[expose] def conjModMatrixEntry {n : ℕ}
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (u : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ)
    (i j : Fin n × Fin n) : ℂ := clmCoord (conjModCLM φ u (elemMatrixCLM n j.1 j.2)) i
theorem conjModMatrixEntry_def {n : ℕ}
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (u : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ) :
    conjModMatrixEntry φ u = fun i j : Fin n × Fin n ↦
      clmCoord (conjModCLM φ u (elemMatrixCLM n j.1 j.2)) i := rfl
@[simp, grind =] theorem conjModMatrixEntry_apply {n : ℕ}
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (u : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ) (i j : Fin n × Fin n) :
    conjModMatrixEntry φ u i j = clmCoord (conjModCLM φ u (elemMatrixCLM n j.1 j.2)) i := rfl

/-- Matrix-vector expansion for `conjModCLM φ u A` in `{elemMatrixCLM n j.1 j.2}`. -/
theorem clmCoord_conjModCLM {n : ℕ}
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (u : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (i : Fin n × Fin n) :
    clmCoord (conjModCLM φ u A) i =
      ∑ j : Fin n × Fin n, conjModMatrixEntry φ u i j * clmCoord A j := by
  conv_lhs => rw [eq_sum_clmCoord_smul_elemMatrixCLM A]
  simp only [map_sum, clmCoord_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_comm]; rfl

private lemma norm_clmCoord_le_opNorm {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (i : Fin n × Fin n) :
    ‖clmCoord T i‖ ≤ ‖T‖ := by
  let M := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T
  have hT : T = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) M :=
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply T).symm
  have hcoord : (T (EuclideanSpace.single i.2 (1 : ℂ))) i.1 = M i.1 i.2 := by
    rw [hT, Matrix.toEuclideanCLM_apply_apply, Finset.sum_eq_single i.2]
    · simp [EuclideanSpace.single]
    · intro k _ hki; simp [EuclideanSpace.single, hki]
    · intro hk; exact absurd (Finset.mem_univ i.2) hk
  calc ‖clmCoord T i‖ = ‖(T (EuclideanSpace.single i.2 (1 : ℂ))) i.1‖ := by rw [hcoord]; rfl
    _ ≤ ‖T (EuclideanSpace.single i.2 (1 : ℂ))‖ := PiLp.norm_apply_le _ i.1
    _ ≤ ‖T‖ * ‖EuclideanSpace.single i.2 (1 : ℂ)‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [(EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℂ)).1 i.2, mul_one]

private lemma opNorm_elemMatrixCLM_le_one {n : ℕ} (i j : Fin n) : ‖elemMatrixCLM n i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hentry : ∀ r : Fin n, ‖elemMatrixCLM n i j x r‖ ^ 2 =
      if r = i then ‖x j‖ ^ 2 else 0 := fun r ↦ by
    rw [elemMatrixCLM_apply, Matrix.toEuclideanCLM_apply_apply, Finset.sum_eq_single j]
    · by_cases hr : r = i <;> simp [hr, Ne.symm]
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp only [hentry, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖x k‖) (Finset.mem_univ j)

private lemma opNorm_le_sum_clmCoord {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    ‖T‖ ≤ ∑ i : Fin n × Fin n, ‖clmCoord T i‖ := by
  conv_lhs => rw [eq_sum_clmCoord_smul_elemMatrixCLM T]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (opNorm_elemMatrixCLM_le_one i.1 i.2)

/-- Finite-dimensional `n² × n²` matrix-entry `L^∞` criterion (`tex:1072-1078`). -/
theorem mem_frakSPw_iff_linfty_matrix {n : ℕ}
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (u : ℕ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    A ∈ frakSPw φ u ↔ ∃ M : ℝ≥0, ∀ᶠ k in Filter.atTop, ∀ i : Fin n × Fin n,
        ‖∑ j : Fin n × Fin n, conjModMatrixEntry φ (u k) i j * clmCoord A j‖ ≤ M := by
  rw [mem_frakSPw_iff_conjModCLM]; constructor
  · rintro ⟨M, hM⟩; exact ⟨M, hM.mono fun k hk i ↦
      (clmCoord_conjModCLM φ (u k) A i ▸ norm_clmCoord_le_opNorm _ i).trans (by exact_mod_cast hk)⟩
  · rintro ⟨M, hM⟩; refine ⟨(n * n : ℝ≥0) * M, hM.mono fun k hk ↦ ?_⟩
    rw [← NNReal.coe_le_coe]; push_cast
    refine (opNorm_le_sum_clmCoord (conjModCLM φ (u k) A)).trans ?_
    calc ∑ i : Fin n × Fin n, ‖clmCoord (conjModCLM φ (u k) A) i‖
        ≤ ∑ _i : Fin n × Fin n, (M : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by rw [clmCoord_conjModCLM]; exact hk i
      _ = (n : ℝ) * (n : ℝ) * (M : ℝ) := by
          simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc]

/-- Unmodified (`φ = id`) finite-dimensional `n² × n²` matrix-entry `L^∞` criterion. -/
theorem mem_frakSIdPw_iff_linfty_matrix {n : ℕ}
    (u : ℕ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    A ∈ frakSIdPw u ↔ ∃ M : ℝ≥0, ∀ᶠ k in Filter.atTop, ∀ i : Fin n × Fin n,
        ‖∑ j : Fin n × Fin n, conjModMatrixEntry
          (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
          (u k) i j * clmCoord A j‖ ≤ M :=
  mem_frakSPw_iff_linfty_matrix
    (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) u A

end FiniteDimMatrixCriterion

/-! ### Finite-Dimensional and Polynomial Adjugate-Determinant Criteria -/
section AdjugateDeterminantCriterion

theorem matrix_isUnit_iff_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] (M : Matrix n n K) : IsUnit M ↔ M.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
theorem matrix_inv_eq_inv_det_smul_adjugate {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] (M : Matrix n n K) : M⁻¹ = (M.det)⁻¹ • M.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

/-- Adjugate operator on `End(EuclideanSpace ℂ (Fin n))`. -/
@[expose] def adjugateCLM {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
    ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T).adjugate
theorem adjugateCLM_def {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    adjugateCLM T = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm T).adjugate := rfl
@[simp] theorem adjugateCLM_toEuclideanCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    adjugateCLM ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) M) =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) M.adjugate := by simp [adjugateCLM_def]

/-- Determinant scalar `detCLM T : ℂ` of `T : End(EuclideanSpace ℂ (Fin n))`. -/
@[expose] def detCLM {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) : ℂ :=
  ContinuousLinearMap.det T
theorem detCLM_def {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    detCLM T = ContinuousLinearMap.det T := rfl
@[simp] theorem detCLM_toEuclideanCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    detCLM ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) M) = M.det := by
  rw [detCLM_def, ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    LinearMap.det_toLpLin]

theorem mul_adjugateCLM {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    T * adjugateCLM T = detCLM T • 1 := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  rw [← e.apply_symm_apply T, adjugateCLM_toEuclideanCLM, detCLM_toEuclideanCLM,
    ← map_mul, Matrix.mul_adjugate, map_smul, map_one]
theorem adjugateCLM_mul {n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    adjugateCLM T * T = detCLM T • 1 := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  rw [← e.apply_symm_apply T, adjugateCLM_toEuclideanCLM, detCLM_toEuclideanCLM,
    ← map_mul, Matrix.adjugate_mul, map_smul, map_one]
theorem isUnit_iff_detCLM_ne_zero {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) : IsUnit T ↔ detCLM T ≠ 0 := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hT : T = e (e.symm T) := (e.apply_symm_apply T).symm
  have hdet : detCLM T = (e.symm T).det := by
    conv_lhs => rw [hT]; exact detCLM_toEuclideanCLM (e.symm T)
  rw [hdet, ← matrix_isUnit_iff_det_ne_zero]
  exact ⟨fun h ↦ h.map e.symm.toRingHom, fun h ↦ hT ▸ h.map e.toRingHom⟩

theorem ringInverse_eq_inv_detCLM_smul_adjugateCLM {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    Ring.inverse T = (detCLM T)⁻¹ • adjugateCLM T := by
  by_cases hdet : detCLM T = 0
  · rw [Ring.inverse_non_unit _ (fun h ↦ ((isUnit_iff_detCLM_ne_zero T).mp h) hdet),
      hdet, inv_zero, zero_smul]
  · have hunit : IsUnit T := (isUnit_iff_detCLM_ne_zero T).mpr hdet
    let u := hunit.unit; have hu : (u : _ →L[ℂ] _) = T := IsUnit.unit_spec hunit
    rw [← hu, Ring.inverse_unit]
    have hmul : T * ((detCLM T)⁻¹ • adjugateCLM T) = 1 := by
      change T ∘L ((detCLM T)⁻¹ • adjugateCLM T) = 1; rw [ContinuousLinearMap.comp_smul]
      change (detCLM T)⁻¹ • (T * adjugateCLM T) = 1
      rw [mul_adjugateCLM, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    calc (↑u⁻¹ : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
        = ↑u⁻¹ * (T * ((detCLM T)⁻¹ • adjugateCLM T)) := by rw [hmul, mul_one]
      _ = (↑u⁻¹ * (u : _ →L[ℂ] _)) * ((detCLM T)⁻¹ • adjugateCLM T) := by rw [hu, mul_assoc]
      _ = (detCLM T)⁻¹ • adjugateCLM T := by rw [Units.inv_mul, one_mul]

/-- Adjugate-determinant Big-O equivalence (`tex:1084-1086`) on `End(ℂⁿ)`. -/
theorem mem_frakSPwCont_iff_adjugate_isBigO {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ] Y)
    {P : ℝ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hP : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (P t))
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    A ∈ frakSPwCont φ P ↔ (fun t ↦ φ (P t * A * adjugateCLM (P t)))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun t ↦ detCLM (P t)) := by
  rw [mem_frakSPwCont_iff, Asymptotics.isBigO_iff]
  have hdet_ne : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), detCLM (P t) ≠ 0 :=
    hP.mono fun t ht ↦ (isUnit_iff_detCLM_ne_zero (P t)).mp ht
  have heq : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖φ (P t * A * adjugateCLM (P t))‖ =
      ‖φ (P t * A * Ring.inverse (P t))‖ * ‖detCLM (P t)‖ := by
    filter_upwards [hdet_ne] with t ht
    have hsmul : φ (P t * A * Ring.inverse (P t)) =
        (detCLM (P t))⁻¹ • φ (P t * A * adjugateCLM (P t)) := by
      rw [ringInverse_eq_inv_detCLM_smul_adjugateCLM]
      change φ ((P t * A) ∘L ((detCLM (P t))⁻¹ • adjugateCLM (P t))) = _
      rw [ContinuousLinearMap.comp_smul, map_smul]; rfl
    rw [hsmul, norm_smul, norm_inv, mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht),
      one_mul]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨⟨max c 0, le_max_right c 0⟩, ?_⟩⟩
  · filter_upwards [hM, heq] with t htM hteq
    rw [hteq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast htM) (norm_nonneg _)
  · filter_upwards [hc, heq, hdet_ne] with t hct hteq htdet
    rw [hteq] at hct; have hpos : 0 < ‖detCLM (P t)‖ := norm_pos_iff.mpr htdet
    exact_mod_cast le_of_mul_le_mul_right
      (hct.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) hpos.le)) hpos

/-- Unmodified (`φ = id`) adjugate-determinant Big-O criterion on `End(ℂⁿ)`. -/
theorem mem_frakSIdPwCont_iff_adjugate_isBigO {n : ℕ}
    {P : ℝ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))}
    (hP : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (P t))
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    A ∈ frakSIdPwCont P ↔ (fun t ↦ P t * A * adjugateCLM (P t))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun t ↦ detCLM (P t)) :=
  mem_frakSPwCont_iff_adjugate_isBigO
    (.id ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) hP A

/-- Matrix version of the adjugate-determinant Big-O equivalence (`tex:1084-1086`). -/
theorem mem_frakSPwCont_matrix_iff_adjugate_isBigO {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ] Y)
    {P : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (P t))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A ∈
        frakSPwCont φ (fun t ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (P t)) ↔
      (fun t ↦ φ ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (P t * A * (P t).adjugate)))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun t ↦ (P t).det) := by
  have hP' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsUnit ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (P t)) :=
    hP.mono fun t ht ↦ ht.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toRingHom
  simpa [map_mul, adjugateCLM_toEuclideanCLM, detCLM_toEuclideanCLM] using
    mem_frakSPwCont_iff_adjugate_isBigO φ hP' ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A)

/-- Perturbation-path specialization `t ↦ Z + t • E t` (`tex:1080-1086`). -/
theorem mem_frakSPwCont_linear_perturb_iff_adjugate_isBigO {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℂ] Y)
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    {E : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hP : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (Z + (t : ℂ) • E t))
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    A ∈ frakSPwCont φ (fun t : ℝ ↦ Z + (t : ℂ) • E t) ↔
      (fun t : ℝ ↦ φ ((Z + (t : ℂ) • E t) * A * adjugateCLM (Z + (t : ℂ) • E t)))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun t : ℝ ↦ detCLM (Z + (t : ℂ) • E t)) :=
  mem_frakSPwCont_iff_adjugate_isBigO φ hP A

private lemma poly_div_pow (p : Polynomial ℂ) (k : ℕ) (hk : k ≤ p.natTrailingDegree) :
    ∃ q : Polynomial ℂ, (∀ x : ℝ, p.eval (x : ℂ) = (x : ℂ) ^ k * q.eval (x : ℂ)) ∧
      (k = p.natTrailingDegree → p ≠ 0 → q.eval 0 ≠ 0) := by
  obtain ⟨q, hq⟩ := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd hk)
  refine ⟨q, fun x ↦ by rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X],
    fun hkeq hp0 hq0 ↦ ?_⟩
  have hcoeff : p.coeff k = 0 := by
    rw [hq, mul_comm, Polynomial.coeff_mul_X_pow', ite_eq_left_iff.mpr (by omega), Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, hq0]
  exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp0) (hkeq ▸ hcoeff)

private lemma tendsto_norm_poly (r : Polynomial ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ ‖r.eval (t : ℂ)‖) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 ‖r.eval 0‖) :=
  (continuous_norm.comp
    ((Polynomial.continuous r).comp Complex.continuous_ofReal)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

private lemma eventually_norm_poly_le (r : Polynomial ℂ) :
    ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖r.eval (t : ℂ)‖ ≤ ‖r.eval 0‖ + 1 :=
  ((tendsto_norm_poly r).eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ ↦ le_of_lt

private lemma eventually_norm_poly_ge {r : Polynomial ℂ} (hr : r.eval 0 ≠ 0) :
    ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖r.eval 0‖ / 2 ≤ ‖r.eval (t : ℂ)‖ :=
  ((tendsto_norm_poly r).eventually
    (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hr)))).mono fun _ ↦ le_of_lt

/-- Polynomial vanishing-order Big-O bound (`tex:1087-1089`). -/
theorem polynomial_isBigO_of_natTrailingDegree_le {p q : Polynomial ℂ}
    (hq0 : q ≠ 0) (hle : p = 0 ∨ q.natTrailingDegree ≤ p.natTrailingDegree) :
    (fun t : ℝ ↦ p.eval (t : ℂ)) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun t : ℝ ↦ q.eval (t : ℂ)) := by
  rcases hle with rfl | hdeg
  · simp [Asymptotics.isBigO_zero]
  · obtain ⟨p₁, hp₁, -⟩ := poly_div_pow p q.natTrailingDegree hdeg
    obtain ⟨q₁, hq₁, hq₁0⟩ := poly_div_pow q q.natTrailingDegree le_rfl
    have hq₁_ne : q₁.eval 0 ≠ 0 := hq₁0 rfl hq0
    have hq₁_pos : 0 < ‖q₁.eval 0‖ / 2 := half_pos (norm_pos_iff.mpr hq₁_ne)
    refine Asymptotics.isBigO_iff.mpr ⟨(‖p₁.eval 0‖ + 1) / (‖q₁.eval 0‖ / 2), ?_⟩
    filter_upwards [eventually_norm_poly_le p₁, eventually_norm_poly_ge hq₁_ne] with t htp htq
    rw [hp₁ t, hq₁ t, norm_mul, norm_mul]
    have hle₁ : ‖p₁.eval (t : ℂ)‖ ≤ ((‖p₁.eval 0‖ + 1) / (‖q₁.eval 0‖ / 2)) * ‖q₁.eval (t : ℂ)‖ :=
      calc ‖p₁.eval (t : ℂ)‖ ≤ ‖p₁.eval 0‖ + 1 := htp
        _ = ((‖p₁.eval 0‖ + 1) / (‖q₁.eval 0‖ / 2)) * (‖q₁.eval 0‖ / 2) := by
            have hnq : ‖q₁.eval 0‖ ≠ 0 := norm_ne_zero_iff.mpr hq₁_ne
            field_simp [hq₁_pos.ne', hnq]
        _ ≤ _ := mul_le_mul_of_nonneg_left htq (by positivity)
    exact (mul_le_mul_of_nonneg_left hle₁ (norm_nonneg _)).trans_eq (by ring)

/-- Reverse polynomial vanishing-order implication (`tex:1087-1089`). -/
theorem natTrailingDegree_le_of_polynomial_isBigO {p q : Polynomial ℂ} (hp0 : p ≠ 0)
    (hO : (fun t : ℝ ↦ p.eval (t : ℂ)) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun t : ℝ ↦ q.eval (t : ℂ))) : q.natTrailingDegree ≤ p.natTrailingDegree := by
  by_contra hlt; have hlt' : p.natTrailingDegree < q.natTrailingDegree := Nat.lt_of_not_le hlt
  obtain ⟨p₁, hp₁, hp₁0⟩ := poly_div_pow p p.natTrailingDegree le_rfl
  obtain ⟨q₁, hq₁, -⟩ := poly_div_pow q q.natTrailingDegree le_rfl
  have hp₁_ne : p₁.eval 0 ≠ 0 := hp₁0 rfl hp0
  have hp₁_pos : 0 < ‖p₁.eval 0‖ / 2 := half_pos (norm_pos_iff.mpr hp₁_ne)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have ht_small : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      max C 0 * (‖q₁.eval 0‖ + 1) * t < ‖p₁.eval 0‖ / 2 := by
    have hid : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Filter.Tendsto (fun t : ℝ ↦ max C 0 * (‖q₁.eval 0‖ + 1) * t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
      simpa using hid.const_mul (max C 0 * (‖q₁.eval 0‖ + 1))
    exact hmul.eventually (Iio_mem_nhds hp₁_pos)
  obtain ⟨t, hCt, htp, htq, htsmall, htIoo⟩ := (hC.and ((eventually_norm_poly_ge hp₁_ne).and
    ((eventually_norm_poly_le q₁).and (ht_small.and (Ioo_mem_nhdsGT zero_lt_one))))).exists
  have htpos : 0 < t := htIoo.1
  rw [hp₁ t, hq₁ t, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos] at hCt
  have hpow : t ^ q.natTrailingDegree ≤ t ^ p.natTrailingDegree * t :=
    (pow_le_pow_of_le_one htpos.le htIoo.2.le hlt').trans_eq (pow_succ t p.natTrailingDegree)
  have hle_rhs : C * (t ^ q.natTrailingDegree * ‖q₁.eval (t : ℂ)‖) ≤
      t ^ p.natTrailingDegree * (max C 0 * (‖q₁.eval 0‖ + 1) * t) := by
    have h1 : C * (t ^ q.natTrailingDegree * ‖q₁.eval (t : ℂ)‖) ≤
        max C 0 * (t ^ q.natTrailingDegree * (‖q₁.eval 0‖ + 1)) :=
      mul_le_mul (le_max_left C 0)
        (mul_le_mul_of_nonneg_left htq (pow_nonneg htpos.le _)) (by positivity) (le_max_right C 0)
    have h2 : max C 0 * (t ^ q.natTrailingDegree * (‖q₁.eval 0‖ + 1)) ≤
        max C 0 * (t ^ p.natTrailingDegree * t * (‖q₁.eval 0‖ + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (le_max_right C 0)
    exact (h1.trans h2).trans_eq (by ring)
  linarith [le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_left htp (pow_nonneg htpos.le _)).trans (hCt.trans hle_rhs))
    (pow_pos htpos _)]

/-- Evaluate a polynomial-entry matrix `M : Matrix (Fin n) (Fin n) (Polynomial ℂ)` at `t : ℂ`. -/
@[expose] def evalMatrixPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (t : ℂ) :
    Matrix (Fin n) (Fin n) ℂ := M.map (Polynomial.evalRingHom t)
theorem evalMatrixPoly_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (t : ℂ) :
    evalMatrixPoly M t = M.map (Polynomial.evalRingHom t) := rfl
@[simp] theorem evalMatrixPoly_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (t : ℂ)
    (i j : Fin n) : evalMatrixPoly M t i j = (M i j).eval t := rfl
@[simp] theorem evalMatrixPoly_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (t : ℂ) :
    evalMatrixPoly (M * N) t = evalMatrixPoly M t * evalMatrixPoly N t := by
  rw [evalMatrixPoly_def, evalMatrixPoly_def, evalMatrixPoly_def, Matrix.map_mul]
@[simp] theorem evalMatrixPoly_adjugate {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (t : ℂ) : evalMatrixPoly M.adjugate t = (evalMatrixPoly M t).adjugate :=
  RingHom.map_adjugate (Polynomial.evalRingHom t) M
@[simp] theorem det_evalMatrixPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (t : ℂ) :
    (evalMatrixPoly M t).det = M.det.eval t :=
  (RingHom.map_det (Polynomial.evalRingHom t) M).symm

/-- For `P.det ≠ 0`, `evalMatrixPoly P t` is eventually invertible as `t → 0⁺`. -/
theorem eventually_isUnit_evalMatrixPoly {n : ℕ}
    {P : Matrix (Fin n) (Fin n) (Polynomial ℂ)} (hdet : P.det ≠ 0) :
    ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (evalMatrixPoly P (t : ℂ)) := by
  have hS_fin : ((Complex.ofReal : ℝ → ℂ) ⁻¹' {z : ℂ | P.det.IsRoot z}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hdet).preimage Complex.ofReal_injective.injOn
  have hne : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t ∉ ((Complex.ofReal : ℝ → ℂ) ⁻¹' {z : ℂ | P.det.IsRoot z}) := by
    let F := hS_fin.toFinset.filter (0 < ·)
    by_cases hne_pos : F.Nonempty
    · have hδ : 0 < F.min' hne_pos := (Finset.mem_filter.mp (F.min'_mem hne_pos)).2
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht hts
      exact absurd (Finset.min'_le F t (Finset.mem_filter.mpr
        ⟨hS_fin.mem_toFinset.mpr hts, ht.1⟩)) ht.2.not_ge
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) hts
      exact hne_pos ⟨t, Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr hts, ht⟩⟩
  exact hne.mono fun t hnt ↦ (matrix_isUnit_iff_det_ne_zero _).mpr (by simpa using hnt)

private lemma evalMatrixPoly_isBigO_iff_entries {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (d : Polynomial ℂ) :
    ((fun t : ℝ ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (evalMatrixPoly Q (t : ℂ)))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun t : ℝ ↦ d.eval (t : ℂ))) ↔
    ∀ i j : Fin n, (fun t : ℝ ↦ (Q i j).eval (t : ℂ)) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun t : ℝ ↦ d.eval (t : ℂ)) := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hcoord : ∀ t : ℝ, ∀ p : Fin n × Fin n,
      clmCoord (e (evalMatrixPoly Q (t : ℂ))) p = (Q p.1 p.2).eval (t : ℂ) := fun t p ↦ by
    rw [clmCoord_apply, e.symm_apply_apply, evalMatrixPoly_apply]
  constructor
  · intro hO i j; obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
    exact Asymptotics.isBigO_iff.mpr ⟨c, hc.mono fun t ht ↦
      hcoord t (i, j) ▸ (norm_clmCoord_le_opNorm (e (evalMatrixPoly Q (t : ℂ))) (i, j)).trans ht⟩
  · intro hall; choose c hc using fun p : Fin n × Fin n ↦ Asymptotics.isBigO_iff.mp (hall p.1 p.2)
    refine Asymptotics.isBigO_iff.mpr ⟨∑ p : Fin n × Fin n, max (c p) 0,
      (Filter.eventually_all.mpr fun p ↦ hc p).mono fun t ht ↦ ?_⟩
    refine (opNorm_le_sum_clmCoord (e (evalMatrixPoly Q (t : ℂ)))).trans ?_
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p _ ↦
      hcoord t p ▸ (ht p).trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (norm_nonneg _))

/-- Polynomial adjugate-determinant trailing-degree characterization (`tex:1087-1090`). -/
theorem mem_frakSIdPwCont_evalMatrixPoly_iff_natTrailingDegree {n : ℕ}
    {P : Matrix (Fin n) (Fin n) (Polynomial ℂ)} (hdet : P.det ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A ∈
        frakSIdPwCont (fun t : ℝ ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
          (evalMatrixPoly P (t : ℂ))) ↔
      ∀ i j : Fin n, (P * A.map Polynomial.C * P.adjugate) i j = 0 ∨
          P.det.natTrailingDegree ≤
            ((P * A.map Polynomial.C * P.adjugate) i j).natTrailingDegree := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  let Q : Matrix (Fin n) (Fin n) (Polynomial ℂ) := P * A.map Polynomial.C * P.adjugate
  have hP_unit : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsUnit (e (evalMatrixPoly P (t : ℂ))) :=
    (eventually_isUnit_evalMatrixPoly hdet).mono fun t ht ↦ ht.map e.toRingHom
  have hQ_eq : ∀ t : ℂ, evalMatrixPoly Q t =
      evalMatrixPoly P t * A * (evalMatrixPoly P t).adjugate := fun t ↦ by
    have hAC : evalMatrixPoly (A.map Polynomial.C) t = A := by
      ext i j; rw [evalMatrixPoly_apply, Matrix.map_apply, Polynomial.eval_C]
    rw [evalMatrixPoly_mul, evalMatrixPoly_mul, evalMatrixPoly_adjugate, hAC]
  have hbig : (e A ∈ frakSIdPwCont (fun t : ℝ ↦ e (evalMatrixPoly P (t : ℂ)))) ↔
      (fun t : ℝ ↦ e (evalMatrixPoly Q (t : ℂ))) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun t : ℝ ↦ P.det.eval (t : ℂ)) := by
    have h1 := mem_frakSIdPwCont_iff_adjugate_isBigO hP_unit (e A)
    have hdet_eq : (fun t : ℝ ↦ detCLM (e (evalMatrixPoly P (t : ℂ)))) =
        (fun t : ℝ ↦ P.det.eval (t : ℂ)) :=
      funext fun t ↦ by rw [detCLM_toEuclideanCLM, det_evalMatrixPoly]
    have hLHS_eq : (fun t : ℝ ↦ e (evalMatrixPoly P (t : ℂ)) * e A *
          adjugateCLM (e (evalMatrixPoly P (t : ℂ)))) =
        (fun t : ℝ ↦ e (evalMatrixPoly Q (t : ℂ))) :=
      funext fun t ↦ by rw [adjugateCLM_toEuclideanCLM, ← map_mul, ← map_mul, hQ_eq]
    rwa [hdet_eq, hLHS_eq] at h1
  rw [hbig, evalMatrixPoly_isBigO_iff_entries]
  refine ⟨fun hall i j ↦ ?_,
    fun hall i j ↦ polynomial_isBigO_of_natTrailingDegree_le hdet (hall i j)⟩
  by_cases hQ0 : Q i j = 0
  · exact Or.inl hQ0
  · exact Or.inr (natTrailingDegree_le_of_polynomial_isBigO hQ0 (hall i j))

/-- Convert `E : Polynomial (Matrix (Fin n) (Fin n) ℂ)` to
`Matrix (Fin n) (Fin n) (Polynomial ℂ)`. -/
def matrixPolyOfPoly {n : ℕ} (E : Polynomial (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  Matrix.of fun i j ↦ ∑ k ∈ E.support, Polynomial.C (E.coeff k i j) * Polynomial.X ^ k

theorem evalMatrixPoly_matrixPolyOfPoly {n : ℕ}
    (E : Polynomial (Matrix (Fin n) (Fin n) ℂ)) (t : ℂ) :
    evalMatrixPoly (matrixPolyOfPoly E) t = E.eval (t • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  ext i j
  rw [evalMatrixPoly_apply, matrixPolyOfPoly, Matrix.of_apply, ← Polynomial.coe_evalRingHom,
    map_sum]
  conv_rhs => rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

/-- Perturbation-polynomial characterization (`tex:1080-1090`). -/
theorem mem_frakSIdPwCont_polyPerturb_iff_natTrailingDegree {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℂ) (E : Polynomial (Matrix (Fin n) (Fin n) ℂ))
    (hdet : (Z.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • matrixPolyOfPoly E).det ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A ∈
        frakSIdPwCont (fun t : ℝ ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
          (Z + (t : ℂ) • E.eval ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))) ↔
      let P := Z.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • matrixPolyOfPoly E
      ∀ i j : Fin n, (P * A.map Polynomial.C * P.adjugate) i j = 0 ∨
          P.det.natTrailingDegree ≤
            ((P * A.map Polynomial.C * P.adjugate) i j).natTrailingDegree := by
  let P : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    Z.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • matrixPolyOfPoly E
  have hP : (fun t : ℝ ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      (Z + (t : ℂ) • E.eval ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))) =
      fun t : ℝ ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (evalMatrixPoly P (t : ℂ)) := by
    ext1 t; congr 1; rw [← evalMatrixPoly_matrixPolyOfPoly E (t : ℂ)]; ext i j
    simp [P, evalMatrixPoly_apply, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  rw [hP]; exact mem_frakSIdPwCont_evalMatrixPoly_iff_natTrailingDegree hdet A

end AdjugateDeterminantCriterion
end
end Papers.arxiv_2410_19161
