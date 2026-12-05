module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Peter Schlosser,
   "Interpolation between domains of powers of operators in quaternionic Banach spaces",
   arXiv:2402.10383, https://arxiv.org/abs/2402.10383, DOI: https://doi.org/10.1090/proc/17020.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quaternion.SSpectrum
public import Papers.arxiv_2402_10383.Foundations
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Unbounded Quaternionic $S$-Spectrum, Operator Power Domains, and $S$-Resolvents

This module formalizes the iterated domain spaces, bounded quaternionic Neumann series identity,
and unbounded $S$-spectral and pseudo $S$-resolvent calculus from Section 2 and the opening of
Section 3 of Fabrizio Colombo and Peter Schlosser, *"Interpolation between domains of powers of
operators in quaternionic Banach spaces"* (`arXiv:2402.10383v1`), under standard Lean axioms:

1. **Iterates of unbounded right $\mathbb{H}$-linear operators and graph-normed domains**:
   `iteratedOp` ($T^n$ on $D(T^n) = \mathrm{T.domainPow}\ n$), domain and evaluation composition
   laws, finite-sum linearity, `DomainPowSpace T n` (defined as `DomainSpace (iteratedOp T n)`)
   with graph norm $\|x\|_{D(T^n)} = \|x\| + \|T^n x\|$, and equivalence between completeness of
   `DomainPowSpace T n` and closedness of the graph of $T^n$.
2. **Bounded quaternionic Neumann series identity**:
   for $T \in \mathcal{B}(X)$ and $s \in \mathbb{H}$ with $\|T\| < \|s\|$, the right-quaternionic
   series identity $\sum_{n=0}^\infty (T^n x) s^{-n-1} = Q_s(T)^{-1}(x \bar{s} - T x)$ motivating
   the quadratic $S$-pencil.
3. **Unbounded $S$-spectrum and pseudo $S$-resolvent calculus**:
   the unbounded quadratic $S$-pencil `sPencilOp` ($Q_s(T) = T^2 - 2\,\mathrm{Re}(s)\,T + \|s\|^2$
   on $D(T^2)$), `sResolventSetOp` ($\rho_S(T)$), `sSpectrumOp` ($\sigma_S(T)$), `sResolventOp`
   ($Q_s^{-1}(T)$), bounded products `mulSResolventOp` ($T Q_s^{-1}(T)$), `quadSResolventOp`
   ($T^2 Q_s^{-1}(T)$), and `iteratedMulSResolventOp` ($T^n Q_s^{-m}(T)$ for $n \le 2m$), together
   with domain regularity gain, operator commutation, the second-order resolvent difference
   identity, multiplicative addition laws, and axial invariance over $[s]$.

## Main declarations

- `Papers.arxiv_2402_10383.iteratedOp`, `Papers.arxiv_2402_10383.DomainPowSpace`,
  `Papers.arxiv_2402_10383.completeSpace_domainPowSpace_iff_isClosed_graph`
- `Papers.arxiv_2402_10383.opRightMulCLM`, `Papers.arxiv_2402_10383.tsum_pow_op_smul_inv_eq`
- `Papers.arxiv_2402_10383.sPencilOp`, `Papers.arxiv_2402_10383.IsPencilInverseOp`,
  `Papers.arxiv_2402_10383.sResolventSetOp`, `Papers.arxiv_2402_10383.sSpectrumOp`,
  `Papers.arxiv_2402_10383.sResolventOp`
- `Papers.arxiv_2402_10383.mulSResolventOp`, `Papers.arxiv_2402_10383.quadSResolventOp`,
  `Papers.arxiv_2402_10383.iteratedMulSResolventOp`
- `Papers.arxiv_2402_10383.iteratedOp_sResolventOp_pow`,
  `Papers.arxiv_2402_10383.sResolventOp_sub_sResolventOp`,
  `Papers.arxiv_2402_10383.iteratedMulSResolventOp_add`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10383v1`):
- Section 2, Definition 2.2 (lines 136–149) and Section 3 (line 508): `iteratedOp`,
  `DomainPowSpace`, `completeSpace_domainPowSpace_iff_isClosed_graph`.
- Section 3, Eq. (3.2) (`\label{Eq_Resolvent_quaternionic}`, lines 299–303):
  `tsum_pow_op_smul_inv_eq`.
- Section 3, Definition 3.1 (`\label{Eq_Q_operator}`, lines 305–314): `sPencilOp`,
  `IsPencilInverseOp`, `sResolventSetOp`, `sSpectrumOp`, `sResolventOp`, `mulSResolventOp`,
  `quadSResolventOp`, `iteratedMulSResolventOp`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Topology MulOpposite Quaternion
open scoped Quaternion RightActions Papers.arxiv_2402_10383

namespace Papers.arxiv_2402_10383

/-! ### 1. Iterated unbounded right $\mathbb{H}$-linear operators and graph-normed domains -/

section IteratedOperators

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- One-step linear restriction of a partially defined linear map $T$ from $D(T^{n+1})$ to
$D(T^n)$. -/
def domainPowStepLM (T : E →ₗ.[R] E) (n : ℕ) :
    T.domainPow (n + 1) →ₗ[R] T.domainPow n where
  toFun x := ⟨T ⟨x.1, T.domainPow_succ_le_domain n x.2⟩, T.apply_mem_domainPow x.2⟩
  map_add' x y := Subtype.ext <| T.map_add ⟨x.1, T.domainPow_succ_le_domain n x.2⟩
    ⟨y.1, T.domainPow_succ_le_domain n y.2⟩
  map_smul' c x := Subtype.ext <| T.map_smul c ⟨x.1, T.domainPow_succ_le_domain n x.2⟩

/-- Linear map underlying the $n$-th iterate $T^n : D(T^n) \to E$. -/
def iteratedOpLM (T : E →ₗ.[R] E) : ∀ n : ℕ, T.domainPow n →ₗ[R] E
  | 0 => (T.domainPow 0).subtype
  | n + 1 => (iteratedOpLM T n).comp (domainPowStepLM T n)

/-- The $n$-th iterate $T^n$ of a partially defined linear operator $T$ on $D(T^n)$. -/
def iteratedOp (T : E →ₗ.[R] E) (n : ℕ) : E →ₗ.[R] E := ⟨T.domainPow n, iteratedOpLM T n⟩

@[simp, grind =]
theorem iteratedOp_domain (T : E →ₗ.[R] E) (n : ℕ) :
    (iteratedOp T n).domain = T.domainPow n := rfl

/-- Syntactic membership transport from `T.domainPow n` to `(iteratedOp T n).domain`. -/
theorem mem_iteratedOp_domain {T : E →ₗ.[R] E} {n : ℕ} {x : E} (hx : x ∈ T.domainPow n) :
    x ∈ (iteratedOp T n).domain := hx

@[simp, grind =]
theorem iteratedOp_zero_apply (T : E →ₗ.[R] E) (x : (iteratedOp T 0).domain) :
    iteratedOp T 0 x = (x : E) := rfl

/-- Recursive evaluation $T^{n+1} x = T^n (T x)$ for $x \in D(T^{n+1})$. -/
theorem iteratedOp_succ_apply (T : E →ₗ.[R] E) (n : ℕ) {x : E} (hx : x ∈ T.domainPow (n + 1)) :
    iteratedOp T (n + 1) ⟨x, mem_iteratedOp_domain hx⟩ =
      iteratedOp T n ⟨T ⟨x, T.domainPow_succ_le_domain n hx⟩,
        mem_iteratedOp_domain (T.apply_mem_domainPow hx)⟩ := rfl

@[simp]
theorem iteratedOp_one_apply (T : E →ₗ.[R] E) {x : E} (hx : x ∈ T.domainPow 1) :
    iteratedOp T 1 ⟨x, mem_iteratedOp_domain hx⟩ =
      T ⟨x, T.domainPow_succ_le_domain 0 hx⟩ := rfl

/-- Congruence for `iteratedOp` under equal iteration exponents and equal ambient vectors. -/
theorem iteratedOp_congr {T : E →ₗ.[R] E} {n₁ n₂ : ℕ} (hn : n₁ = n₂) {x₁ x₂ : E} (hx : x₁ = x₂)
    {h₁ : x₁ ∈ (iteratedOp T n₁).domain} {h₂ : x₂ ∈ (iteratedOp T n₂).domain} :
    iteratedOp T n₁ ⟨x₁, h₁⟩ = iteratedOp T n₂ ⟨x₂, h₂⟩ := by
  subst hn; subst hx; rfl

/-- Addition law for iterated domains: $x \in D(T^{m+n}) \iff x \in D(T^n) \wedge T^n x \in
D(T^m)$. -/
theorem mem_domainPow_add {T : E →ₗ.[R] E} {m n : ℕ} {x : E} :
    x ∈ T.domainPow (m + n) ↔
      ∃ hx : x ∈ T.domainPow n,
        iteratedOp T n ⟨x, mem_iteratedOp_domain hx⟩ ∈ T.domainPow m := by
  induction n generalizing x with
  | zero => exact ⟨fun hx ↦ ⟨by simp, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  | succ n ih =>
    rw [Nat.add_succ, LinearPMap.mem_domainPow_succ]
    exact ⟨fun ⟨hx1, hTx⟩ ↦ let ⟨hTxn, hiter⟩ := ih.mp hTx
        ⟨LinearPMap.mem_domainPow_succ.mpr ⟨hx1, hTxn⟩, hiter⟩,
      fun ⟨hx, hiter⟩ ↦ ⟨T.domainPow_succ_le_domain n hx,
        ih.mpr ⟨T.apply_mem_domainPow hx, hiter⟩⟩⟩

/-- Composition law $T^{m+n} x = T^m (T^n x)$ for $x \in D(T^{m+n})$. -/
theorem iteratedOp_add_apply (T : E →ₗ.[R] E) (m n : ℕ) {x : E} (hx : x ∈ T.domainPow (m + n)) :
    iteratedOp T (m + n) ⟨x, mem_iteratedOp_domain hx⟩ =
      iteratedOp T m ⟨iteratedOp T n ⟨x, mem_iteratedOp_domain (mem_domainPow_add.mp hx).1⟩,
        mem_iteratedOp_domain (mem_domainPow_add.mp hx).2⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (T.apply_mem_domainPow hx)

/-- Outer evaluation $T^{n+1} x = T (T^n x)$ for $x \in D(T^{n+1})$. -/
theorem iteratedOp_succ_apply_outer (T : E →ₗ.[R] E) (n : ℕ) {x : E}
    (hx : x ∈ T.domainPow (n + 1)) :
    iteratedOp T (n + 1) ⟨x, mem_iteratedOp_domain hx⟩ =
      T ⟨iteratedOp T n ⟨x, mem_iteratedOp_domain (T.domainPow_succ_le n hx)⟩,
        T.domainPow_succ_le_domain 0 ((mem_domainPow_add (m := 1) (n := n)).mp
          (by simpa [Nat.add_comm] using hx)).2⟩ := by
  have hx' : x ∈ T.domainPow (1 + n) := by simpa [Nat.add_comm] using hx
  exact (iteratedOp_congr (Nat.add_comm n 1) rfl).trans (iteratedOp_add_apply T 1 n hx')

/-- Finite-sum evaluation for `iteratedOp T n` over `S.attach`. -/
theorem iteratedOp_sum {ι : Type*} (T : E →ₗ.[R] E) (n : ℕ) (S : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ S, f i ∈ T.domainPow n) :
    iteratedOp T n ⟨∑ i ∈ S, f i, mem_iteratedOp_domain (Submodule.sum_mem _ hf)⟩ =
      ∑ i ∈ S.attach, iteratedOp T n ⟨f i.1, mem_iteratedOp_domain (hf i.1 i.2)⟩ := by
  let g : {i // i ∈ S} → T.domainPow n := fun i ↦ ⟨f i.1, hf i.1 i.2⟩
  have hsub : (⟨∑ i ∈ S, f i, Submodule.sum_mem _ hf⟩ : T.domainPow n) = ∑ i ∈ S.attach, g i :=
    Subtype.ext <| (Finset.sum_attach S f).symm.trans (Submodule.coe_sum _ g S.attach).symm
  exact (congrArg (iteratedOpLM T n) hsub).trans (map_sum (iteratedOpLM T n) g S.attach)

end IteratedOperators

section DomainPowSpace

/-- Construct a continuous right $\mathbb{H}$-linear map from a linear norm bound. -/
def mkQuatCLMOfBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℍᵐᵒᵖ E]
    [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℍᵐᵒᵖ F]
    [IsScalarTower ℝ ℍᵐᵒᵖ F] (f : E →ₗ[ℍᵐᵒᵖ] F) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C * ‖x‖) :
    E →L[ℍᵐᵒᵖ] F :=
  mkQuatCLM ((f.restrictScalars ℝ).mkContinuous C h) (fun x s ↦ by
    change f (x <• s) = (f x) <• s; exact f.map_smul (op s) x)

@[simp, grind =]
theorem mkQuatCLMOfBound_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module ℍᵐᵒᵖ F] [IsScalarTower ℝ ℍᵐᵒᵖ F] (f : E →ₗ[ℍᵐᵒᵖ] F) (C : ℝ)
    (h : ∀ x, ‖f x‖ ≤ C * ‖x‖) (x : E) : mkQuatCLMOfBound f C h x = f x := rfl

/-- Operator norm bound for `mkQuatCLMOfBound`. -/
theorem norm_mkQuatCLMOfBound_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module ℍᵐᵒᵖ F] [IsScalarTower ℝ ℍᵐᵒᵖ F] (f : E →ₗ[ℍᵐᵒᵖ] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C * ‖x‖) : ‖mkQuatCLMOfBound f C h‖ ≤ C :=
  opNorm_le_bound _ hC h

/-- The domain $D(T^n)$ equipped with the graph norm $\|x\|_{D(T^n)} = \|x\| + \|T^n x\|$. -/
abbrev DomainPowSpace {X : Type*} [AddCommGroup X] [Module ℍᵐᵒᵖ X]
    (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) : Type _ :=
  DomainSpace (iteratedOp T n)

namespace DomainPowSpace

variable {X : Type*} [NormedAddCommGroup X] [Module ℍᵐᵒᵖ X] {T : X →ₗ.[ℍᵐᵒᵖ] X} {n : ℕ}

/-- Construct an element of `DomainPowSpace T n` from `v : X` and `hv : v ∈ T.domainPow n`. -/
def ofMem (v : X) (hv : v ∈ T.domainPow n) : DomainPowSpace T n :=
  DomainSpace.ofMem v (mem_iteratedOp_domain hv)

@[simp, grind =]
theorem val_ofMem (v : X) (hv : v ∈ T.domainPow n) : (ofMem v hv : DomainPowSpace T n).val = v :=
  rfl

/-- Membership `x.val ∈ T.domainPow n` for `x : DomainPowSpace T n`. -/
theorem mem_domainPow (x : DomainPowSpace T n) : x.val ∈ T.domainPow n := x.prop

/-- Action $T^n x \in X$ for $x \in D(T^n)$. -/
def evalOp (x : DomainPowSpace T n) : X := iteratedOp T n x.toSubtype

@[grind =]
theorem evalOp_def (x : DomainPowSpace T n) :
    x.evalOp = iteratedOp T n x.toSubtype := rfl

@[simp] theorem evalOp_zero : (0 : DomainPowSpace T n).evalOp = 0 := (iteratedOp T n).map_zero
@[simp] theorem evalOp_add (x y : DomainPowSpace T n) :
    (x + y).evalOp = x.evalOp + y.evalOp := (iteratedOp T n).map_add x.toSubtype y.toSubtype
@[simp] theorem evalOp_neg (x : DomainPowSpace T n) : (-x).evalOp = -x.evalOp :=
  (iteratedOp T n).map_neg x.toSubtype
@[simp] theorem evalOp_sub (x y : DomainPowSpace T n) :
    (x - y).evalOp = x.evalOp - y.evalOp := (iteratedOp T n).map_sub x.toSubtype y.toSubtype
@[simp] theorem evalOp_smul_quatOp (q : ℍᵐᵒᵖ) (x : DomainPowSpace T n) :
    (q • x).evalOp = q • x.evalOp := (iteratedOp T n).map_smul q x.toSubtype
@[simp] theorem evalOp_smul_real [Module ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]
    (r : ℝ) (x : DomainPowSpace T n) : (r • x).evalOp = r • x.evalOp := by
  rw [evalOp_def, DomainSpace.toSubtype_smul_real, ← op_smul_coe_real x.toSubtype r,
    pmap_map_op_smul, op_smul_coe_real, evalOp_def]

/-- Norm comparison $\|x\| \le \|x\|_{D(T^n)}$. -/
theorem norm_val_le (x : DomainPowSpace T n) : ‖x.val‖ ≤ ‖x‖ := DomainSpace.norm_val_le x

/-- Norm comparison $\|T^n x\| \le \|x\|_{D(T^n)}$. -/
theorem norm_evalOp_le (x : DomainPowSpace T n) : ‖x.evalOp‖ ≤ ‖x‖ := DomainSpace.norm_apply_le x

/-- Continuous right $\mathbb{H}$-linear inclusion $D(T^n) \hookrightarrow X$. -/
def valCLM [NormedSpace ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) :
    DomainPowSpace T n →L[ℍᵐᵒᵖ] X :=
  DomainSpace.valCLM (iteratedOp T n)

@[simp, grind =]
theorem valCLM_apply [NormedSpace ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] (x : DomainPowSpace T n) :
    valCLM T n x = x.val := rfl

/-- Continuous right $\mathbb{H}$-linear operator $T^n : D(T^n) \to X$. -/
def iteratedApplyCLM [NormedSpace ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) :
    DomainPowSpace T n →L[ℍᵐᵒᵖ] X :=
  DomainSpace.applyCLM (iteratedOp T n)

@[simp, grind =]
theorem iteratedApplyCLM_apply [NormedSpace ℝ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]
    (x : DomainPowSpace T n) : iteratedApplyCLM T n x = x.evalOp := rfl

end DomainPowSpace

/-- In a complete normed space $X$, `DomainPowSpace T n` is complete iff the graph of $T^n$ is
closed in $X \times X$. -/
theorem completeSpace_domainPowSpace_iff_isClosed_graph {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X] [CompleteSpace X]
    (T : X →ₗ.[ℍᵐᵒᵖ] X) (n : ℕ) :
    CompleteSpace (DomainPowSpace T n) ↔
      IsClosed ((iteratedOp T n).graph : Set (X × X)) :=
  isClosedQuatOp_iff_isClosed_graph

end DomainPowSpace

/-! ### 2. Bounded quaternionic Neumann series identity -/

section BoundedNeumannSeries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [NormSMulClass ℍᵐᵒᵖ X] [IsScalarTower ℝ ℍᵐᵒᵖ X]

variable (X) in
/-- Right scalar multiplication $x \mapsto x \cdot q$ on $X$ as a continuous $\mathbb{R}$-linear
operator. -/
def opRightMulCLM (q : ℍ) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x <• q
      map_add' := fun x y ↦ smul_add (op q) x y
      map_smul' := fun r x ↦ (smul_comm r (op q) x).symm }
    ‖q‖ (fun x ↦ by
      change ‖x <• q‖ ≤ ‖q‖ * ‖x‖
      rw [norm_op_smul, mul_comm])

@[simp, grind =]
theorem opRightMulCLM_apply (q : ℍ) (x : X) : opRightMulCLM X q x = x <• q := rfl

/-- Bounded quaternionic Neumann series: for a bounded right $\mathbb{H}$-linear operator $T$ on
a right quaternionic Banach space $X$ and $s \in \mathbb{H}$ with $\|T\| < \|s\|$,
$\sum_{n=0}^\infty (T^n x) s^{-n-1} = Q_s(T)^{-1} (x \bar{s} - T x)$. -/
theorem tsum_pow_op_smul_inv_eq [CompleteSpace X] (T : X →L[ℍᵐᵒᵖ] X) {s : ℍ}
    (hs : ‖T‖ < ‖s‖) (x : X) :
    (∑' n : ℕ, ((T ^ n) x) <• ((s⁻¹) ^ (n + 1))) =
      Ring.inverse (Quaternion.sQuadraticPencil s (toRealCLM T))
        (x <• star s - T x) := by
  set TR : X →L[ℝ] X := toRealCLM T
  have hs' : ‖TR‖ < ‖s‖ := hs
  have hspos : 0 < ‖s‖ := (norm_nonneg TR).trans_lt hs'
  have hs0 : s ≠ 0 := norm_pos_iff.mp hspos
  set Rs_inv : X →L[ℝ] X := opRightMulCLM X s⁻¹
  set U : X →L[ℝ] X := Rs_inv * TR
  have hRs_le : ‖Rs_inv‖ ≤ ‖s⁻¹‖ :=
    LinearMap.mkContinuous_norm_le _ (norm_nonneg s⁻¹) _
  have hU_lt : ‖U‖ < 1 := calc
    ‖U‖ ≤ ‖Rs_inv‖ * ‖TR‖ := norm_mul_le _ _
    _ ≤ ‖s⁻¹‖ * ‖TR‖ := mul_le_mul_of_nonneg_right hRs_le (norm_nonneg TR)
    _ < 1 := by rw [norm_inv, inv_mul_lt_iff₀ hspos, mul_one]; exact hs'
  have hU_pow : ∀ n : ℕ, (U ^ n) x = ((T ^ n) x) <• ((s⁻¹) ^ n) := by
    intro n; induction n with
    | zero => exact (one_smul ℍᵐᵒᵖ x).symm
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change (T (((T ^ n) x) <• ((s⁻¹) ^ n))) <• s⁻¹ = _
      rw [clm_map_op_smul, ← op_smul_op_smul, ← pow_succ]
      have hTn : T ((T ^ n) x) = (T ^ (n + 1)) x := by
        change (T * T ^ n) x = (T ^ (n + 1)) x; rw [← pow_succ']
      rw [hTn]
  have hU_comm : U * Rs_inv = Rs_inv * U := by
    ext y
    change (T (y <• s⁻¹)) <• s⁻¹ = ((T y) <• s⁻¹) <• s⁻¹
    rw [clm_map_op_smul]
  have hsumU : Summable (fun n : ℕ ↦ U ^ n) := summable_geometric_of_norm_lt_one hU_lt
  let evalX : (X →L[ℝ] X) →L[ℝ] X := ContinuousLinearMap.apply ℝ X x
  have hsum_vec : HasSum (fun n : ℕ ↦ ((T ^ n) x) <• ((s⁻¹) ^ (n + 1)))
      (Rs_inv ((∑' n : ℕ, U ^ n) x)) := by
    have h1 := hsumU.hasSum.map (Rs_inv.comp evalX) (Rs_inv.comp evalX).continuous
    refine h1.congr_fun fun n ↦ ?_
    change ((T ^ n) x) <• ((s⁻¹) ^ (n + 1)) = Rs_inv ((U ^ n) x)
    rw [opRightMulCLM_apply, hU_pow, ← op_smul_op_smul, ← pow_succ]
  set z : X := ∑' n : ℕ, ((T ^ n) x) <• ((s⁻¹) ^ (n + 1))
  have hz_eq : z = Rs_inv ((∑' n : ℕ, U ^ n) x) := hsum_vec.tsum_eq
  have h1U : (1 - U) z = x <• s⁻¹ := by
    rw [hz_eq]
    change ((1 - U) * Rs_inv) ((∑' n : ℕ, U ^ n) x) = _
    have hcomm1 : (1 - U) * Rs_inv = Rs_inv * (1 - U) := by
      rw [sub_mul, one_mul, hU_comm, mul_sub, mul_one]
    rw [hcomm1]
    change Rs_inv (((1 - U) * ∑' n : ℕ, U ^ n) x) = _
    rw [mul_neg_geom_series U hU_lt]; rfl
  have hzs : z <• s = x + T z := by
    have h := congrArg (fun v : X ↦ v <• s) h1U
    change (z - (T z) <• s⁻¹) <• s = (x <• s⁻¹) <• s at h
    rw [smul_sub, ← op_smul_op_smul, ← op_smul_op_smul, inv_mul_cancel₀ hs0, op_smul_one,
      op_smul_one] at h
    exact eq_add_of_sub_eq h
  have hQz : Quaternion.sQuadraticPencil s TR z = x <• star s - T x := by
    have hT2z : (TR ^ 2) z = (T z) <• s - T x := by
      have h := congrArg T hzs
      rw [clm_map_op_smul, map_add] at h
      change T (T z) = _
      exact eq_sub_of_add_eq' h.symm
    have hnsqz : (‖s‖ ^ 2) • z = x <• star s + (T z) <• star s := by
      have h := congrArg (fun v : X ↦ v <• star s) hzs
      have hss : ((‖s‖ ^ 2 : ℝ) : ℍ) = s * star s := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
      rw [add_op_smul, ← op_smul_op_smul, ← hss, op_smul_coe_real] at h
      exact h
    have h2re : (2 * s.re) • T z = (T z) <• s + (T z) <• star s := by
      have hs_add : ((2 * s.re : ℝ) : ℍ) = s + star s := by ext <;> simp [two_mul]
      rw [← op_smul_coe_real (T z) (2 * s.re), hs_add, op_smul_add]
    rw [Quaternion.sQuadraticPencil_def, add_apply, sub_apply, smul_apply, smul_apply,
      one_apply_eq_self]
    change (TR ^ 2) z - (2 * s.re) • T z + (‖s‖ ^ 2) • z = _
    rw [hT2z, h2re, hnsqz]; abel
  have hQunit : IsUnit (Quaternion.sQuadraticPencil s TR) :=
    Quaternion.mem_sResolventSet_iff.mp (Quaternion.mem_sResolventSet_of_norm_lt hs')
  calc z = (Ring.inverse (Quaternion.sQuadraticPencil s TR) * Quaternion.sQuadraticPencil s TR) z :=
          by rw [Ring.inverse_mul_cancel _ hQunit, one_apply_eq_self]
    _ = Ring.inverse (Quaternion.sQuadraticPencil s TR) (x <• star s - T x) := by
          rw [mul_apply_eq_comp, hQz]

end BoundedNeumannSeries

/-! ### 3. Unbounded $S$-spectrum and pseudo $S$-resolvent operators -/

section UnboundedSSpectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℍᵐᵒᵖ X]
  [IsScalarTower ℝ ℍᵐᵒᵖ X]

/-- Auxiliary two-parameter quadratic operator $T^2 - 2 a T + b^2$ on $D(T^2)$. -/
def sPencilAux (T : X →ₗ.[ℍᵐᵒᵖ] X) (a b : ℝ) : X →ₗ.[ℍᵐᵒᵖ] X where
  domain := T.domainPow 2
  toFun := iteratedOpLM T 2 -
    (2 * a) • ((iteratedOpLM T 1).comp (Submodule.inclusion (T.domainPow_succ_le 1))) +
    (b ^ 2) • (T.domainPow 2).subtype

/-- The unbounded quadratic $S$-pencil $Q_s(T) = T^2 - 2\,\mathrm{Re}(s)\,T + \|s\|^2$ on
$D(Q_s(T)) = D(T^2)$. -/
def sPencilOp (T : X →ₗ.[ℍᵐᵒᵖ] X) (s : ℍ) : X →ₗ.[ℍᵐᵒᵖ] X := sPencilAux T s.re ‖s‖

@[simp, grind =]
theorem sPencilOp_domain (T : X →ₗ.[ℍᵐᵒᵖ] X) (s : ℍ) :
    (sPencilOp T s).domain = T.domainPow 2 := rfl

/-- Syntactic membership transport from `T.domainPow 2` to `(sPencilOp T s).domain`. -/
theorem mem_sPencilOp_domain {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ} {x : X} (hx : x ∈ T.domainPow 2) :
    x ∈ (sPencilOp T s).domain := hx

/-- Syntactic membership transport from `(sPencilOp T s).domain` to `T.domainPow 2`. -/
theorem of_mem_sPencilOp_domain {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ} {x : X}
    (hx : x ∈ (sPencilOp T s).domain) : x ∈ T.domainPow 2 := hx

@[simp, grind =]
theorem sPencilOp_apply (T : X →ₗ.[ℍᵐᵒᵖ] X) (s : ℍ) (x : (sPencilOp T s).domain) :
    sPencilOp T s x =
      iteratedOp T 2 ⟨x.1, mem_iteratedOp_domain (of_mem_sPencilOp_domain x.2)⟩ -
        (2 * s.re) • iteratedOp T 1 ⟨x.1,
          mem_iteratedOp_domain (T.domainPow_succ_le 1 (of_mem_sPencilOp_domain x.2))⟩ +
        (‖s‖ ^ 2) • (x : X) := rfl

/-- Predicate stating that $R \in \mathcal{B}(X)$ is the bounded two-sided inverse of $Q_s(T)$. -/
def IsPencilInverseOp (T : X →ₗ.[ℍᵐᵒᵖ] X) (s : ℍ) (R : X →L[ℍᵐᵒᵖ] X) : Prop :=
  (∀ y : X, ∃ hy : R y ∈ T.domainPow 2, sPencilOp T s ⟨R y, mem_sPencilOp_domain hy⟩ = y) ∧
    ∀ x : T.domainPow 2, R (sPencilOp T s ⟨x.1, mem_sPencilOp_domain x.2⟩) = (x : X)

/-- Uniqueness of the bounded inverse of $Q_s(T)$. -/
theorem IsPencilInverseOp.unique {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ} {R₁ R₂ : X →L[ℍᵐᵒᵖ] X}
    (h₁ : IsPencilInverseOp T s R₁) (h₂ : IsPencilInverseOp T s R₂) : R₁ = R₂ := by
  ext y; obtain ⟨hy, hQy⟩ := h₂.1 y
  calc R₁ y = R₁ (sPencilOp T s ⟨R₂ y, mem_sPencilOp_domain hy⟩) := by rw [hQy]
    _ = R₂ y := h₁.2 ⟨R₂ y, hy⟩

/-- The $S$-resolvent set $\rho_S(T) = \{s \in \mathbb{H} \mid Q_s^{-1}(T) \in \mathcal{B}(X)\}$. -/
def sResolventSetOp (T : X →ₗ.[ℍᵐᵒᵖ] X) : Set ℍ :=
  {s : ℍ | ∃ R : X →L[ℍᵐᵒᵖ] X, IsPencilInverseOp T s R}

@[simp, grind =]
theorem mem_sResolventSetOp_iff {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ} :
    s ∈ sResolventSetOp T ↔ ∃ R : X →L[ℍᵐᵒᵖ] X, IsPencilInverseOp T s R := Iff.rfl

/-- The $S$-spectrum $\sigma_S(T) = \mathbb{H} \setminus \rho_S(T)$. -/
def sSpectrumOp (T : X →ₗ.[ℍᵐᵒᵖ] X) : Set ℍ := (sResolventSetOp T)ᶜ

@[simp, grind =]
theorem mem_sSpectrumOp_iff {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ} :
    s ∈ sSpectrumOp T ↔ s ∉ sResolventSetOp T := Iff.rfl

/-- The pseudo $S$-resolvent $Q_s^{-1}(T) \in \mathcal{B}(X)$ ($0$ outside $\rho_S(T)$). -/
def sResolventOp (T : X →ₗ.[ℍᵐᵒᵖ] X) (s : ℍ) : X →L[ℍᵐᵒᵖ] X := by
  classical exact if hs : s ∈ sResolventSetOp T then hs.choose else 0

/-- For $s \in \rho_S(T)$, `sResolventOp T s` is the bounded inverse of `sPencilOp T s`. -/
theorem isPencilInverseOp_sResolventOp {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) : IsPencilInverseOp T s (sResolventOp T s) := by
  classical rw [sResolventOp, dite_eq_left_of_eq_true (eq_true hs)]; exact hs.choose_spec

/-- Any bounded inverse of `sPencilOp T s` coincides with `sResolventOp T s`. -/
theorem eq_sResolventOp_of_isPencilInverseOp {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ} {R : X →L[ℍᵐᵒᵖ] X}
    (hR : IsPencilInverseOp T s R) : R = sResolventOp T s :=
  hR.unique (isPencilInverseOp_sResolventOp ⟨R, hR⟩)

/-- Outside $\rho_S(T)$, `sResolventOp T s` vanishes. -/
theorem sResolventOp_eq_zero_of_notMem {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∉ sResolventSetOp T) : sResolventOp T s = 0 := by
  classical exact dite_eq_right_of_eq_false (eq_false hs)

/-- For $s \in \rho_S(T)$, $Q_s^{-1}(T)$ maps $X$ into $D(T^2)$. -/
theorem sResolventOp_mem_domainPow_two {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) (y : X) : sResolventOp T s y ∈ T.domainPow 2 :=
  ((isPencilInverseOp_sResolventOp hs).1 y).choose

/-- Right inverse identity $Q_s(T) (Q_s^{-1}(T) y) = y$ for $s \in \rho_S(T)$ and $y \in X$. -/
@[simp]
theorem sPencilOp_sResolventOp {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) (y : X) :
    sPencilOp T s ⟨sResolventOp T s y,
      mem_sPencilOp_domain (sResolventOp_mem_domainPow_two hs y)⟩ = y :=
  ((isPencilInverseOp_sResolventOp hs).1 y).choose_spec

/-- Left inverse identity $Q_s^{-1}(T) (Q_s(T) x) = x$ for $s \in \rho_S(T)$ and $x \in D(T^2)$. -/
theorem sResolventOp_sPencilOp {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) (x : (sPencilOp T s).domain) :
    sResolventOp T s (sPencilOp T s x) = (x : X) :=
  (isPencilInverseOp_sResolventOp hs).2 ⟨x.1, of_mem_sPencilOp_domain x.2⟩

/-- For $s \in \rho_S(T)$, `sResolventOp T s` is injective. -/
theorem sResolventOp_injective {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ} (hs : s ∈ sResolventSetOp T) :
    Function.Injective (sResolventOp T s) := fun y₁ y₂ h ↦ by
  rw [← sPencilOp_sResolventOp hs y₁, ← sPencilOp_sResolventOp hs y₂]
  exact congrArg (sPencilOp T s) (Subtype.ext h)

/-- Axial invariance of the unbounded pencil $Q_s(T)$ over $[p]$. -/
theorem sPencilOp_eq_of_mem_sAxialSphere (T : X →ₗ.[ℍᵐᵒᵖ] X) {p q : ℍ}
    (hq : q ∈ Quaternion.sAxialSphere p) : sPencilOp T q = sPencilOp T p := by
  rw [sPencilOp, sPencilOp, hq.1, hq.2]

private lemma isPencilInverseOp_of_mem_sAxialSphere {T : X →ₗ.[ℍᵐᵒᵖ] X} {p q : ℍ}
    (hq : q ∈ Quaternion.sAxialSphere p) {R : X →L[ℍᵐᵒᵖ] X} (hR : IsPencilInverseOp T p R) :
    IsPencilInverseOp T q R := by
  have heval : ∀ {u : X} (hu : u ∈ T.domainPow 2),
      sPencilOp T q ⟨u, mem_sPencilOp_domain hu⟩ =
        sPencilOp T p ⟨u, mem_sPencilOp_domain hu⟩ := fun hu ↦ by
    simp only [sPencilOp_apply, hq.1, hq.2]
  exact ⟨fun y ↦ let ⟨hy, hQy⟩ := hR.1 y; ⟨hy, (heval hy).trans hQy⟩,
    fun x ↦ (congrArg R (heval x.2)).trans (hR.2 x)⟩

/-- The $S$-resolvent set $\rho_S(T)$ is axially symmetric in $\mathbb{H}$. -/
theorem isAxiallySymmetric_sResolventSetOp (T : X →ₗ.[ℍᵐᵒᵖ] X) :
    Quaternion.IsAxiallySymmetric (sResolventSetOp T) :=
  Quaternion.isAxiallySymmetric_iff.mpr fun _ ⟨R, hR⟩ _ hq ↦
    ⟨R, isPencilInverseOp_of_mem_sAxialSphere hq hR⟩

/-- Axial invariance of `sResolventOp T` over $[p]$. -/
theorem sResolventOp_eq_of_mem_sAxialSphere (T : X →ₗ.[ℍᵐᵒᵖ] X) {p q : ℍ}
    (hq : q ∈ Quaternion.sAxialSphere p) : sResolventOp T q = sResolventOp T p := by
  by_cases hp : p ∈ sResolventSetOp T
  · exact (eq_sResolventOp_of_isPencilInverseOp
      (isPencilInverseOp_of_mem_sAxialSphere hq (isPencilInverseOp_sResolventOp hp))).symm
  · have hq_not : q ∉ sResolventSetOp T := fun hq_res ↦
      hp (Quaternion.isAxiallySymmetric_iff.mp (isAxiallySymmetric_sResolventSetOp T) q hq_res
        (Quaternion.mem_sAxialSphere_comm.mp hq))
    rw [sResolventOp_eq_zero_of_notMem hq_not, sResolventOp_eq_zero_of_notMem hp]

private lemma real_smul_mem_domainPow {T : X →ₗ.[ℍᵐᵒᵖ] X} {k : ℕ} (r : ℝ) {u : X}
    (hu : u ∈ T.domainPow k) : r • u ∈ T.domainPow k := by
  rw [← op_smul_coe_real u r]; exact Submodule.smul_mem _ _ hu

/-- Regularity gain: $z \in D(T^k) \implies Q_s^{-1}(T) z \in D(T^{k + 2})$ for
$s \in \rho_S(T)$. -/
theorem sResolventOp_mem_domainPow_add_two {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) {k : ℕ} {z : X} (hz : z ∈ T.domainPow k) :
    sResolventOp T s z ∈ T.domainPow (k + 2) := by
  induction k with
  | zero => exact sResolventOp_mem_domainPow_two hs z
  | succ k ih =>
    have hw : sResolventOp T s z ∈ T.domainPow (k + 2) := ih (T.domainPow_succ_le k hz)
    have hw2 : sResolventOp T s z ∈ T.domainPow 2 :=
      T.domainPow_antitone (by omega : 2 ≤ k + 2) hw
    refine (mem_domainPow_add (m := k + 1) (n := 2)).mpr ⟨hw2, ?_⟩
    have hQ := sPencilOp_sResolventOp hs z; simp only [sPencilOp_apply] at hQ
    have hT2 : iteratedOp T 2 ⟨sResolventOp T s z, mem_iteratedOp_domain hw2⟩ =
        z + (2 * s.re) •
          iteratedOp T 1 ⟨sResolventOp T s z, mem_iteratedOp_domain (T.domainPow_succ_le 1 hw2)⟩ -
          (‖s‖ ^ 2) • sResolventOp T s z :=
      (eq_add_of_sub_eq (eq_sub_of_add_eq hQ)).trans (by abel)
    rw [hT2]
    have hTw_k1 : iteratedOp T 1 ⟨sResolventOp T s z,
        mem_iteratedOp_domain (T.domainPow_succ_le 1 hw2)⟩ ∈ T.domainPow (k + 1) := by
      rw [iteratedOp_one_apply (T := T) (T.domainPow_succ_le 1 hw2)]
      exact T.apply_mem_domainPow hw
    exact Submodule.sub_mem _ (Submodule.add_mem _ hz (real_smul_mem_domainPow _ hTw_k1))
      (real_smul_mem_domainPow _ (T.domainPow_succ_le (k + 1) hw))

/-- Domain descent: $Q_s^{-1}(T) z \in D(T^{k + 2}) \implies z \in D(T^k)$ for $s \in \rho_S(T)$. -/
theorem mem_domainPow_of_sResolventOp_mem {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) {k : ℕ} {z : X}
    (hw : sResolventOp T s z ∈ T.domainPow (k + 2)) : z ∈ T.domainPow k := by
  have hw2 : sResolventOp T s z ∈ T.domainPow 2 := T.domainPow_antitone (by omega : 2 ≤ k + 2) hw
  rw [← sPencilOp_sResolventOp hs z, sPencilOp_apply]
  have hT2 : iteratedOp T 2 ⟨sResolventOp T s z, mem_iteratedOp_domain hw2⟩ ∈ T.domainPow k :=
    (mem_domainPow_add (m := k) (n := 2)).mp hw |>.2
  have hT1 : iteratedOp T 1 ⟨sResolventOp T s z,
      mem_iteratedOp_domain (T.domainPow_succ_le 1 hw2)⟩ ∈ T.domainPow k := by
    rw [iteratedOp_one_apply (T := T) (T.domainPow_succ_le 1 hw2)]
    exact T.apply_mem_domainPow (T.domainPow_succ_le (k + 1) hw)
  exact Submodule.add_mem _ (Submodule.sub_mem _ hT2 (real_smul_mem_domainPow _ hT1))
    (real_smul_mem_domainPow _ (T.domainPow_antitone (by omega : k ≤ k + 2) hw))

/-- Iterated regularity gain: $z \in D(T^k) \implies Q_s^{-m}(T) z \in D(T^{k + 2m})$. -/
theorem sResolventOp_pow_mem_domainPow_add {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) (m : ℕ) {k : ℕ} {z : X} (hz : z ∈ T.domainPow k) :
    ((sResolventOp T s) ^ m) z ∈ T.domainPow (k + 2 * m) := by
  induction m generalizing k z with
  | zero => simpa using hz
  | succ m ih =>
    change (sResolventOp T s ^ m) (sResolventOp T s z) ∈ T.domainPow (k + 2 * (m + 1))
    rw [show k + 2 * (m + 1) = (k + 2) + 2 * m by omega]
    exact ih (sResolventOp_mem_domainPow_add_two hs hz)

/-- For $s \in \rho_S(T)$ and $m \in \mathbb{N}$, $Q_s^{-m}(T)$ maps $X$ into $D(T^{2m})$. -/
theorem sResolventOp_pow_mem_domainPow {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) (m : ℕ) (y : X) :
    ((sResolventOp T s) ^ m) y ∈ T.domainPow (2 * m) := by
  simpa using sResolventOp_pow_mem_domainPow_add hs m (k := 0) (z := y) (by simp)

/-- Iterated domain descent: $Q_s^{-m}(T) z \in D(T^{k + 2m}) \implies z \in D(T^k)$. -/
theorem mem_domainPow_of_sResolventOp_pow_mem {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) (m : ℕ) {k : ℕ} {z : X}
    (hw : ((sResolventOp T s) ^ m) z ∈ T.domainPow (k + 2 * m)) : z ∈ T.domainPow k := by
  induction m generalizing k z with
  | zero => simpa using hw
  | succ m ih =>
    change (sResolventOp T s ^ m) (sResolventOp T s z) ∈ _ at hw
    rw [show k + 2 * (m + 1) = (k + 2) + 2 * m by omega] at hw
    exact mem_domainPow_of_sResolventOp_mem hs (ih hw)

/-- Commutation $T (Q_s^{-1}(T) z) = Q_s^{-1}(T) (T z)$ for $z \in D(T)$ and $s \in \rho_S(T)$. -/
theorem iteratedOp_one_sResolventOp {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) {z : X} (hz : z ∈ T.domainPow 1) :
    iteratedOp T 1 ⟨sResolventOp T s z,
        mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs z))⟩ =
      sResolventOp T s (iteratedOp T 1 ⟨z, mem_iteratedOp_domain hz⟩) := by
  set w := sResolventOp T s z
  have hw3 : w ∈ T.domainPow 3 := sResolventOp_mem_domainPow_add_two hs hz
  have hw2 : w ∈ T.domainPow 2 := T.domainPow_succ_le 2 hw3
  have hw1 : w ∈ T.domainPow 1 := T.domainPow_succ_le 1 hw2
  have hTw2 : iteratedOp T 1 ⟨w, mem_iteratedOp_domain hw1⟩ ∈ T.domainPow 2 :=
    (mem_domainPow_add (m := 2) (n := 1)).mp hw3 |>.2
  refine (sResolventOp_sPencilOp hs ⟨iteratedOp T 1 ⟨w, mem_iteratedOp_domain hw1⟩,
    mem_sPencilOp_domain hTw2⟩).symm.trans (congrArg (sResolventOp T s) ?_)
  have hT2w_1 : iteratedOp T 2 ⟨w, mem_iteratedOp_domain hw2⟩ ∈ T.domainPow 1 :=
    (mem_domainPow_add (m := 1) (n := 2)).mp (by simpa using hw3) |>.2
  have hTw_1 : iteratedOp T 1 ⟨w, mem_iteratedOp_domain hw1⟩ ∈ T.domainPow 1 :=
    T.domainPow_succ_le 1 hTw2
  rw [sPencilOp_apply, (iteratedOp_add_apply T 2 1 hw3).symm.trans
    (iteratedOp_add_apply T 1 2 (by simpa using hw3))]
  have h2_inner : iteratedOp T 1 ⟨iteratedOp T 1 ⟨w, mem_iteratedOp_domain hw1⟩,
      mem_iteratedOp_domain hTw_1⟩ = iteratedOp T 2 ⟨w, mem_iteratedOp_domain hw2⟩ :=
    (iteratedOp_add_apply T 1 1 hw2).symm
  rw [h2_inner]
  let u2 : DomainPowSpace T 1 := DomainPowSpace.ofMem _ hT2w_1
  let u1 : DomainPowSpace T 1 := DomainPowSpace.ofMem _ hTw_1
  let u0 : DomainPowSpace T 1 := DomainPowSpace.ofMem _ hw1
  have hcomb : (u2 - (2 * s.re) • u1 + (‖s‖ ^ 2) • u0).evalOp =
      u2.evalOp - (2 * s.re) • u1.evalOp + (‖s‖ ^ 2) • u0.evalOp := by
    rw [DomainPowSpace.evalOp_add, DomainPowSpace.evalOp_sub,
      DomainPowSpace.evalOp_smul_real, DomainPowSpace.evalOp_smul_real]
  have hQ := sPencilOp_sResolventOp hs z; simp only [sPencilOp_apply] at hQ
  have hval : (u2 - (2 * s.re) • u1 + (‖s‖ ^ 2) • u0 : DomainPowSpace T 1).val = z := by
    simpa [w, u2, u1, u0] using hQ
  exact hcomb.symm.trans (iteratedOp_congr rfl hval)

/-- Commutation $T^k (Q_s^{-m}(T) z) = Q_s^{-m}(T) (T^k z)$ for $z \in D(T^k)$. -/
theorem iteratedOp_sResolventOp_pow {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) (k m : ℕ) {z : X} (hz : z ∈ T.domainPow k) :
    iteratedOp T k ⟨((sResolventOp T s) ^ m) z,
        mem_iteratedOp_domain (T.domainPow_antitone (by omega : k ≤ k + 2 * m)
          (sResolventOp_pow_mem_domainPow_add hs m hz))⟩ =
      ((sResolventOp T s) ^ m) (iteratedOp T k ⟨z, mem_iteratedOp_domain hz⟩) := by
  have h1 : ∀ (j : ℕ) {u : X} (hu : u ∈ T.domainPow j),
      iteratedOp T j ⟨sResolventOp T s u,
          mem_iteratedOp_domain (T.domainPow_antitone (by omega : j ≤ j + 2)
            (sResolventOp_mem_domainPow_add_two hs hu))⟩ =
        sResolventOp T s (iteratedOp T j ⟨u, mem_iteratedOp_domain hu⟩) := by
    intro j; induction j with
    | zero => intro _ _; rfl
    | succ j ihj =>
      intro u hu
      have hRu : sResolventOp T s u ∈ T.domainPow (j + 1) :=
        T.domainPow_antitone (by omega : j + 1 ≤ j + 1 + 2)
          (sResolventOp_mem_domainPow_add_two hs hu)
      rw [iteratedOp_add_apply T j 1 hRu, iteratedOp_add_apply T j 1 hu]
      have hTR := iteratedOp_one_sResolventOp hs (T.domainPow_antitone (by omega : 1 ≤ j + 1) hu)
      have hTu : iteratedOp T 1 ⟨u,
          mem_iteratedOp_domain (T.domainPow_antitone (by omega : 1 ≤ j + 1) hu)⟩ ∈
          T.domainPow j := (mem_domainPow_add (m := j) (n := 1)).mp hu |>.2
      exact (iteratedOp_congr rfl hTR).trans (ihj hTu)
  induction m generalizing z with
  | zero => rfl
  | succ m ihm =>
    have hRz : sResolventOp T s z ∈ T.domainPow k :=
      T.domainPow_antitone (by omega : k ≤ k + 2) (sResolventOp_mem_domainPow_add_two hs hz)
    exact (ihm hRz).trans (congrArg (⇑((sResolventOp T s) ^ m)) (h1 k hz))

/-- Bounded product operator $T Q_s^{-1}(T) \in \mathcal{B}(X)$ ($0$ when undefined). -/
def mulSResolventOp (T : X →ₗ.[ℍᵐᵒᵖ] X) (s : ℍ) : X →L[ℍᵐᵒᵖ] X := by
  classical
  exact if h : ∃ (hs : s ∈ sResolventSetOp T) (B : X →L[ℍᵐᵒᵖ] X),
      ∀ y : X, B y = iteratedOp T 1 ⟨sResolventOp T s y,
        mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs y))⟩
    then h.choose_spec.choose else 0

/-- Closed-graph boundedness and pointwise formula for $T Q_s^{-1}(T)$ when $T$ is closed on a
Banach space $X$. -/
theorem mulSResolventOp_apply [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [hclosed : CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T) (y : X) :
    mulSResolventOp T s y =
      iteratedOp T 1 ⟨sResolventOp T s y,
        mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs y))⟩ := by
  classical
  let gₗ : X →ₗ[ℍᵐᵒᵖ] X :=
    { toFun := fun z ↦ iteratedOp T 1 ⟨sResolventOp T s z,
        mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs z))⟩
      map_add' := fun z₁ z₂ ↦ by
        have h := (iteratedOp T 1).map_add
          ⟨sResolventOp T s z₁,
            mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs z₁))⟩
          ⟨sResolventOp T s z₂,
            mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs z₂))⟩
        exact (iteratedOp_congr rfl (map_add (sResolventOp T s) z₁ z₂)).trans h
      map_smul' := fun q z ↦ by
        have h := (iteratedOp T 1).map_smul q
          ⟨sResolventOp T s z,
            mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs z))⟩
        exact (iteratedOp_congr rfl (map_smul (sResolventOp T s) q z)).trans h }
  have hTclosed := (completeSpace_domainPowSpace_iff_isClosed_graph T 1).mp hclosed
  have hg_closed : IsClosed ((gₗ.restrictScalars ℝ).graph : Set (X × X)) := by
    have heq : ((gₗ.restrictScalars ℝ).graph : Set (X × X)) =
        (fun p : X × X ↦ (sResolventOp T s p.1, p.2)) ⁻¹'
          ((iteratedOp T 1).graph : Set (X × X)) := by
      ext ⟨z, w⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage,
        LinearPMap.mem_graph_iff]
      refine ⟨fun hw ↦ ⟨⟨sResolventOp T s z,
          mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs z))⟩,
          rfl, hw.symm⟩,
        fun ⟨u, hu1, hu2⟩ ↦ hu2.symm.trans (iteratedOp_congr rfl hu1)⟩
    rw [heq]
    exact hTclosed.preimage (((sResolventOp T s).continuous.comp continuous_fst).prodMk
      continuous_snd)
  have hex : ∃ (hs' : s ∈ sResolventSetOp T) (B' : X →L[ℍᵐᵒᵖ] X),
      ∀ z : X, B' z = iteratedOp T 1 ⟨sResolventOp T s z,
        mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs' z))⟩ :=
    ⟨hs, ⟨gₗ, (gₗ.restrictScalars ℝ).continuous_of_isClosed_graph hg_closed⟩, fun _ ↦ rfl⟩
  rw [mulSResolventOp, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.choose_spec y

/-- Commutativity of $T Q_s^{-1}(T)$ and $Q_s^{-1}(T)$ in $\mathcal{B}(X)$ for $s \in \rho_S(T)$. -/
theorem commute_mulSResolventOp_sResolventOp [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T) :
    Commute (mulSResolventOp T s) (sResolventOp T s) := by
  ext y; change mulSResolventOp T s (sResolventOp T s y) = sResolventOp T s (mulSResolventOp T s y)
  rw [mulSResolventOp_apply hs, mulSResolventOp_apply hs]
  exact iteratedOp_one_sResolventOp hs (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs y))

/-- Second-order resolvent difference identity for $p, q \in \rho_S(T)$. -/
theorem sResolventOp_sub_sResolventOp [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {p q : ℍ}
    (hp : p ∈ sResolventSetOp T) (hq : q ∈ sResolventSetOp T) :
    sResolventOp T p - sResolventOp T q = sResolventOp T p *
      ((2 * (p.re - q.re)) • mulSResolventOp T q - (‖p‖ ^ 2 - ‖q‖ ^ 2) • sResolventOp T q) := by
  ext y
  change sResolventOp T p y - sResolventOp T q y =
    sResolventOp T p ((2 * (p.re - q.re)) • mulSResolventOp T q y -
      (‖p‖ ^ 2 - ‖q‖ ^ 2) • sResolventOp T q y)
  set w : (sPencilOp T p).domain :=
    ⟨sResolventOp T q y, mem_sPencilOp_domain (sResolventOp_mem_domainPow_two hq y)⟩
  have hdiff : y - sPencilOp T p w =
      (2 * (p.re - q.re)) • mulSResolventOp T q y - (‖p‖ ^ 2 - ‖q‖ ^ 2) • sResolventOp T q y := by
    have hqy := sPencilOp_sResolventOp hq y; simp only [sPencilOp_apply] at hqy
    rw [sPencilOp_apply, mulSResolventOp_apply hq]; simp only [w, mul_sub, sub_smul]
    nth_rw 1 [← hqy]; abel
  rw [← hdiff, map_sub, sResolventOp_sPencilOp hp w]

/-- Bounded operator $T^2 Q_s^{-1}(T) = I + 2\,\mathrm{Re}(s)\,T Q_s^{-1}(T) -
\|s\|^2 Q_s^{-1}(T)$. -/
def quadSResolventOp (T : X →ₗ.[ℍᵐᵒᵖ] X) (s : ℍ) : X →L[ℍᵐᵒᵖ] X :=
  1 + (2 * s.re) • mulSResolventOp T s - (‖s‖ ^ 2) • sResolventOp T s

/-- Definitional expansion of `quadSResolventOp`. -/
theorem quadSResolventOp_def (T : X →ₗ.[ℍᵐᵒᵖ] X) (s : ℍ) :
    quadSResolventOp T s = 1 + (2 * s.re) • mulSResolventOp T s - (‖s‖ ^ 2) • sResolventOp T s :=
  rfl

/-- Bounded operator $T^n Q_s^{-m}(T) \in \mathcal{B}(X)$ for $n \le 2m$ and $s \in \rho_S(T)$. -/
def iteratedMulSResolventOp (T : X →ₗ.[ℍᵐᵒᵖ] X) (s : ℍ) (n m : ℕ) : X →L[ℍᵐᵒᵖ] X := by
  classical
  exact if s ∈ sResolventSetOp T then
    if n ≤ m then (mulSResolventOp T s) ^ n * (sResolventOp T s) ^ (m - n)
    else if n ≤ 2 * m then (quadSResolventOp T s) ^ (n - m) * (mulSResolventOp T s) ^ (2 * m - n)
    else 0
  else 0

/-- Pointwise evaluation of `(mulSResolventOp T s) ^ k` as $T^k Q_s^{-k}(T)$. -/
theorem mulSResolventOp_pow_apply [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T) (k : ℕ) (w : X) :
    ((mulSResolventOp T s) ^ k) w = iteratedOp T k ⟨((sResolventOp T s) ^ k) w,
      mem_iteratedOp_domain (T.domainPow_antitone (by omega : k ≤ 2 * k)
        (sResolventOp_pow_mem_domainPow hs k w))⟩ := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    change (mulSResolventOp T s ^ k) (mulSResolventOp T s w) = _
    rw [ih, mulSResolventOp_apply hs]
    have hcomm := (iteratedOp_sResolventOp_pow hs 1 k
      (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs w))).symm
    exact (iteratedOp_congr rfl hcomm).trans (iteratedOp_add_apply T k 1
      (T.domainPow_antitone (by omega : k + 1 ≤ 2 * (k + 1))
        (sResolventOp_pow_mem_domainPow hs (k + 1) w))).symm

/-- Pointwise evaluation of `(quadSResolventOp T s) ^ k` as $T^{2k} Q_s^{-k}(T)$. -/
theorem quadSResolventOp_pow_apply [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T) (k : ℕ) (w : X) :
    ((quadSResolventOp T s) ^ k) w = iteratedOp T (2 * k) ⟨((sResolventOp T s) ^ k) w,
      mem_iteratedOp_domain (sResolventOp_pow_mem_domainPow hs k w)⟩ := by
  have h1 : ∀ u : X, quadSResolventOp T s u = iteratedOp T 2
      ⟨sResolventOp T s u, mem_iteratedOp_domain (sResolventOp_mem_domainPow_two hs u)⟩ :=
    fun u ↦ by
      have hQ := sPencilOp_sResolventOp hs u; simp only [sPencilOp_apply] at hQ
      simp only [quadSResolventOp, sub_apply, add_apply, one_apply_eq_self, smul_apply,
        mulSResolventOp_apply hs]; nth_rw 1 [← hQ]; abel
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    change (quadSResolventOp T s ^ k) (quadSResolventOp T s w) = _
    rw [ih, h1 w]
    exact (iteratedOp_congr rfl
      (iteratedOp_sResolventOp_pow hs 2 k (sResolventOp_mem_domainPow_two hs w)).symm).trans
      (iteratedOp_add_apply T (2 * k) 2 (sResolventOp_pow_mem_domainPow hs (k + 1) w)).symm

/-- Factorization `iteratedMulSResolventOp T s n m = (T Q_s^{-1})^n (Q_s^{-1})^{m-n}`
($n \le m$). -/
theorem iteratedMulSResolventOp_eq_of_le {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) {n m : ℕ} (hle : n ≤ m) :
    iteratedMulSResolventOp T s n m = (mulSResolventOp T s) ^ n * (sResolventOp T s) ^ (m - n) := by
  classical simp [iteratedMulSResolventOp, hs, hle]

/-- Factorization `iteratedMulSResolventOp T s n m = (T^2 Q_s^{-1})^{n-m} (T Q_s^{-1})^{2m-n}` for
$m < n \le 2m$. -/
theorem iteratedMulSResolventOp_eq_of_lt {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) {n m : ℕ} (hlt : m < n) (hnm : n ≤ 2 * m) :
    iteratedMulSResolventOp T s n m =
      (quadSResolventOp T s) ^ (n - m) * (mulSResolventOp T s) ^ (2 * m - n) := by
  classical simp [iteratedMulSResolventOp, hs, Nat.not_le.mpr hlt, hnm]

/-- Pointwise evaluation of `iteratedMulSResolventOp T s n m` for $n \le 2m$. -/
theorem iteratedMulSResolventOp_apply [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T)
    {n m : ℕ} (hnm : n ≤ 2 * m) (y : X) :
    iteratedMulSResolventOp T s n m y =
      iteratedOp T n ⟨((sResolventOp T s) ^ m) y,
        mem_iteratedOp_domain
          (T.domainPow_antitone hnm (sResolventOp_pow_mem_domainPow hs m y))⟩ := by
  by_cases hle : n ≤ m
  · rw [iteratedMulSResolventOp_eq_of_le hs hle]
    change (mulSResolventOp T s ^ n) ((sResolventOp T s ^ (m - n)) y) = _
    rw [mulSResolventOp_pow_apply hs n]
    refine iteratedOp_congr rfl ?_
    change ((sResolventOp T s ^ n) * (sResolventOp T s ^ (m - n))) y = _
    rw [← pow_add, Nat.add_sub_of_le hle]
  · rw [iteratedMulSResolventOp_eq_of_lt hs (Nat.lt_of_not_ge hle) hnm]
    change (quadSResolventOp T s ^ (n - m)) ((mulSResolventOp T s ^ (2 * m - n)) y) = _
    rw [mulSResolventOp_pow_apply hs (2 * m - n), quadSResolventOp_pow_apply hs (n - m)]
    have hcomm := (iteratedOp_sResolventOp_pow hs (2 * m - n) (n - m)
      (T.domainPow_antitone (by omega)
        (sResolventOp_pow_mem_domainPow hs (2 * m - n) y))).symm
    have hm_eq : (n - m) + (2 * m - n) = m := by omega
    have hn_eq : 2 * (n - m) + (2 * m - n) = n := by omega
    have hRmy : ((sResolventOp T s) ^ m) y ∈ T.domainPow (2 * (n - m) + (2 * m - n)) := by
      rw [hn_eq]; exact T.domainPow_antitone hnm (sResolventOp_pow_mem_domainPow hs m y)
    have hpow_eq : ((sResolventOp T s) ^ (n - m)) (((sResolventOp T s) ^ (2 * m - n)) y) =
        ((sResolventOp T s) ^ m) y := by
      change ((sResolventOp T s ^ (n - m)) * (sResolventOp T s ^ (2 * m - n))) y = _
      rw [← pow_add, hm_eq]
    have hcomm' : ((sResolventOp T s) ^ (n - m))
          (iteratedOp T (2 * m - n) ⟨((sResolventOp T s) ^ (2 * m - n)) y,
            mem_iteratedOp_domain (T.domainPow_antitone (by omega)
              (sResolventOp_pow_mem_domainPow hs (2 * m - n) y))⟩) =
        iteratedOp T (2 * m - n) ⟨((sResolventOp T s) ^ m) y,
          mem_iteratedOp_domain (T.domainPow_antitone (by omega : 2 * m - n ≤ 2 * m)
            (sResolventOp_pow_mem_domainPow hs m y))⟩ :=
      hcomm.trans (iteratedOp_congr rfl hpow_eq)
    exact (iteratedOp_congr rfl hcomm').trans
      ((iteratedOp_add_apply T (2 * (n - m)) (2 * m - n) hRmy).symm.trans
        (iteratedOp_congr hn_eq rfl))

@[simp]
theorem iteratedMulSResolventOp_zero_left {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) (m : ℕ) :
    iteratedMulSResolventOp T s 0 m = (sResolventOp T s) ^ m := by
  simpa using iteratedMulSResolventOp_eq_of_le hs (Nat.zero_le m)

@[simp]
theorem iteratedMulSResolventOp_one_one {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) : iteratedMulSResolventOp T s 1 1 = mulSResolventOp T s := by
  simpa using iteratedMulSResolventOp_eq_of_le hs (le_refl 1)

@[simp]
theorem iteratedMulSResolventOp_two_one {T : X →ₗ.[ℍᵐᵒᵖ] X} {s : ℍ}
    (hs : s ∈ sResolventSetOp T) : iteratedMulSResolventOp T s 2 1 = quadSResolventOp T s := by
  simpa using iteratedMulSResolventOp_eq_of_lt hs (by omega : 1 < 2) (le_refl 2)

/-- Multiplicative addition law
`T^{n₁+n₂} Q_s^{-(m₁+m₂)} = (T^{n₁} Q_s^{-m₁}) (T^{n₂} Q_s^{-m₂})`. -/
theorem iteratedMulSResolventOp_add [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T)
    {n₁ m₁ n₂ m₂ : ℕ} (h₁ : n₁ ≤ 2 * m₁) (h₂ : n₂ ≤ 2 * m₂) :
    iteratedMulSResolventOp T s (n₁ + n₂) (m₁ + m₂) =
      iteratedMulSResolventOp T s n₁ m₁ * iteratedMulSResolventOp T s n₂ m₂ := by
  ext y
  change iteratedMulSResolventOp T s (n₁ + n₂) (m₁ + m₂) y =
    iteratedMulSResolventOp T s n₁ m₁ (iteratedMulSResolventOp T s n₂ m₂ y)
  rw [iteratedMulSResolventOp_apply hs (by omega) y, iteratedMulSResolventOp_apply hs h₂ y,
    iteratedMulSResolventOp_apply hs h₁]
  have hcomm := (iteratedOp_sResolventOp_pow hs n₂ m₁
    (T.domainPow_antitone h₂ (sResolventOp_pow_mem_domainPow hs m₂ y))).symm
  have hRmy := T.domainPow_antitone (by omega : n₁ + n₂ ≤ 2 * (m₁ + m₂))
    (sResolventOp_pow_mem_domainPow hs (m₁ + m₂) y)
  have hpow : ((sResolventOp T s) ^ m₁) (((sResolventOp T s) ^ m₂) y) =
      ((sResolventOp T s) ^ (m₁ + m₂)) y := by
    change ((sResolventOp T s ^ m₁) * (sResolventOp T s ^ m₂)) y = _; rw [← pow_add]
  exact ((iteratedOp_congr rfl (hcomm.trans (iteratedOp_congr rfl hpow))).trans
    (iteratedOp_add_apply T n₁ n₂ hRmy).symm).symm

/-- When $k + n \le 2m$, `iteratedMulSResolventOp T s n m` maps $X$ into $D(T^k)$. -/
theorem iteratedMulSResolventOp_mem_domainPow [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T)
    {k n m : ℕ} (hknm : k + n ≤ 2 * m) (y : X) :
    iteratedMulSResolventOp T s n m y ∈ T.domainPow k := by
  rw [iteratedMulSResolventOp_apply hs (by omega) y]
  exact (mem_domainPow_add (m := k) (n := n)).mp
    (T.domainPow_antitone hknm (sResolventOp_pow_mem_domainPow hs m y)) |>.2

/-- Applying $T^k$ to $T^n Q_s^{-m}(T) y$ yields $T^{k+n} Q_s^{-m}(T) y$ when $k + n \le 2m$. -/
theorem iteratedOp_iteratedMulSResolventOp [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T)
    {k n m : ℕ} (hknm : k + n ≤ 2 * m) (y : X) :
    iteratedOp T k ⟨iteratedMulSResolventOp T s n m y,
        mem_iteratedOp_domain (iteratedMulSResolventOp_mem_domainPow hs hknm y)⟩ =
      iteratedMulSResolventOp T s (k + n) m y := by
  rw [iteratedMulSResolventOp_apply hs hknm y]
  have hRmy := T.domainPow_antitone hknm (sResolventOp_pow_mem_domainPow hs m y)
  exact (iteratedOp_congr rfl (iteratedMulSResolventOp_apply hs (by omega) y)).trans
    (iteratedOp_add_apply T k n hRmy).symm

/-- Commuting $k$ powers of $T$ past $Q_s^{-m}(T)$ for $x \in D(T^k)$:
$T^n Q_s^{-m}(T) x = T^{n-k} Q_s^{-m}(T) (T^k x)$. -/
theorem iteratedOp_sResolventOp_pow_eq_iteratedMul [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T)
    {k n m : ℕ} (hkn : k ≤ n) (hnm : n - k ≤ 2 * m) {x : X} (hx : x ∈ T.domainPow k) :
    iteratedOp T n ⟨((sResolventOp T s) ^ m) x,
        mem_iteratedOp_domain (T.domainPow_antitone (by omega : n ≤ k + 2 * m)
          (sResolventOp_pow_mem_domainPow_add hs m hx))⟩ =
      iteratedMulSResolventOp T s (n - k) m (iteratedOp T k ⟨x, mem_iteratedOp_domain hx⟩) := by
  rw [iteratedMulSResolventOp_apply hs hnm]
  have hn_eq : (n - k) + k = n := Nat.sub_add_cancel hkn
  have hRmx : ((sResolventOp T s) ^ m) x ∈ T.domainPow ((n - k) + k) := by
    rw [hn_eq]; exact T.domainPow_antitone (by omega) (sResolventOp_pow_mem_domainPow_add hs m hx)
  exact (iteratedOp_congr hn_eq.symm rfl (h₂ := mem_iteratedOp_domain hRmx)).trans
    ((iteratedOp_add_apply T (n - k) k hRmx).trans
      (iteratedOp_congr rfl (iteratedOp_sResolventOp_pow hs k m hx)))

/-- Evaluation of $T^n Q_s^{-m}(T) x$ as $T^{n-k} Q_s^{-m}(T) (T^k x)$ for $x \in D(T^k)$ and
$k \le n \le 2m$. -/
theorem iteratedMulSResolventOp_apply_of_mem_domainPow [CompleteSpace X] {T : X →ₗ.[ℍᵐᵒᵖ] X}
    [CompleteSpace (DomainPowSpace T 1)] {s : ℍ} (hs : s ∈ sResolventSetOp T)
    {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ 2 * m) {x : X} (hx : x ∈ T.domainPow k) :
    iteratedMulSResolventOp T s n m x =
      iteratedMulSResolventOp T s (n - k) m (iteratedOp T k ⟨x, mem_iteratedOp_domain hx⟩) := by
  rw [iteratedMulSResolventOp_apply hs hnm x]
  exact iteratedOp_sResolventOp_pow_eq_iteratedMul hs hkn (by omega) hx

/-- Axial invariance of `mulSResolventOp T` over $[p]$. -/
theorem mulSResolventOp_eq_of_mem_sAxialSphere (T : X →ₗ.[ℍᵐᵒᵖ] X) {p q : ℍ}
    (hq : q ∈ Quaternion.sAxialSphere p) : mulSResolventOp T q = mulSResolventOp T p := by
  have hmem : (q ∈ sResolventSetOp T) = (p ∈ sResolventSetOp T) := propext
    ⟨fun h ↦ Quaternion.isAxiallySymmetric_iff.mp (isAxiallySymmetric_sResolventSetOp T) q h
      (Quaternion.mem_sAxialSphere_comm.mp hq),
     fun h ↦ Quaternion.isAxiallySymmetric_iff.mp (isAxiallySymmetric_sResolventSetOp T) p h hq⟩
  have hR := sResolventOp_eq_of_mem_sAxialSphere T hq
  classical
  have hex : (∃ (hs : q ∈ sResolventSetOp T) (B : X →L[ℍᵐᵒᵖ] X),
      ∀ y : X, B y = iteratedOp T 1 ⟨sResolventOp T q y,
        mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs y))⟩) ↔
      (∃ (hs : p ∈ sResolventSetOp T) (B : X →L[ℍᵐᵒᵖ] X),
      ∀ y : X, B y = iteratedOp T 1 ⟨sResolventOp T p y,
        mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs y))⟩) := by
    constructor <;> rintro ⟨hs, B, hB⟩
    · exact ⟨hmem ▸ hs, B, fun y ↦ (hB y).trans (iteratedOp_congr rfl (DFunLike.congr_fun hR y))⟩
    · exact ⟨hmem.symm ▸ hs, B, fun y ↦
        (hB y).trans (iteratedOp_congr rfl (DFunLike.congr_fun hR y).symm)⟩
  by_cases hp : ∃ (hs : p ∈ sResolventSetOp T) (B : X →L[ℍᵐᵒᵖ] X),
      ∀ y : X, B y = iteratedOp T 1 ⟨sResolventOp T p y,
        mem_iteratedOp_domain (T.domainPow_succ_le 1 (sResolventOp_mem_domainPow_two hs y))⟩
  · have hq' := hex.mpr hp
    rw [mulSResolventOp, dite_eq_left_of_eq_true (eq_true hq'),
      mulSResolventOp, dite_eq_left_of_eq_true (eq_true hp)]
    ext y
    rw [hq'.choose_spec.choose_spec y, hp.choose_spec.choose_spec y]
    exact iteratedOp_congr rfl (DFunLike.congr_fun hR y)
  · rw [mulSResolventOp, dite_eq_right_of_eq_false (eq_false (mt hex.mp hp)),
      mulSResolventOp, dite_eq_right_of_eq_false (eq_false hp)]

/-- Axial invariance of `iteratedMulSResolventOp T` over $[p]$. -/
theorem iteratedMulSResolventOp_eq_of_mem_sAxialSphere (T : X →ₗ.[ℍᵐᵒᵖ] X) {p q : ℍ}
    (hq : q ∈ Quaternion.sAxialSphere p) (n m : ℕ) :
    iteratedMulSResolventOp T q n m = iteratedMulSResolventOp T p n m := by
  have hiff : q ∈ sResolventSetOp T ↔ p ∈ sResolventSetOp T :=
    ⟨fun h ↦ Quaternion.isAxiallySymmetric_iff.mp (isAxiallySymmetric_sResolventSetOp T) q h
      (Quaternion.mem_sAxialSphere_comm.mp hq),
     fun h ↦ Quaternion.isAxiallySymmetric_iff.mp (isAxiallySymmetric_sResolventSetOp T) p h hq⟩
  have hquad : quadSResolventOp T q = quadSResolventOp T p := by
    simp [quadSResolventOp, hq.1, hq.2, mulSResolventOp_eq_of_mem_sAxialSphere T hq,
      sResolventOp_eq_of_mem_sAxialSphere T hq]
  classical
  simp only [iteratedMulSResolventOp, hiff, mulSResolventOp_eq_of_mem_sAxialSphere T hq,
    sResolventOp_eq_of_mem_sAxialSphere T hq, hquad]

end UnboundedSSpectrum

end Papers.arxiv_2402_10383
