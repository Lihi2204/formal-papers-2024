module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li,
   Li Yang, "A Quantum Automatic Tool for Finding Impossible Differentials", arXiv:2407.10056,
   https://arxiv.org/abs/2407.10056. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Simon
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Probability.IID
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Automatic Impossible Differential Search

This module defines the mathematical objects, quantum states, sampling distributions, block
cipher models, linear structures, and truncated differentials formalized from
Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li, and Li Yang,
*"A Quantum Automatic Tool for Finding Impossible Differentials"* (`arXiv:2407.10056`,
compiled source `main.tex`).

## Main definitions

* Section 2.1–2.2 (`main.tex:111-168`): `xorOracleEquiv`, `xorOracleUnitary`, `IsPeriod`,
  `simonPromise`, `simonEpsilon`, `simonDeferredState`, `simonSubroutineDist`, `simonSampleDist`,
  `orthogonalSubgroup`.
* Section 2.3 (`main.tex:170-186`): `IsLinearStructureDuad`, `IsLinearStructure` (Definition 1),
  `IsMatch`, `linearStructureSpace`, `linearStructureSubmodule`, `findStructG`.
* Section 3.1 (`main.tex:191-262`): `matchProb`, `findStructTheta`, `findStructStep1State`,
  `findStructStep2State`, `findStructStep3State`, `findStructFiber`, `findStructPostState`,
  `findStructStep6State`, `findStructDeferredState`, `findStructSubroutineDist`,
  `findStructSampleDist`, `findStructOutputDist`.
* Section 3.2 (`main.tex:263-366`): `RoundBlockCipher`, `IteratedBlockCipher`, `IsProbOneDiff`,
  `IsImpoDiff`, `cipherTheta`, `cipherSplitTheta`, `findImpoDiffSplitDist`,
  `findImpoDiffAllDist`.
* Section 4.1 (`main.tex:419-514`): `TruncatedDiff`, `truncatedSet`, `TruncatedContradict`,
  `truncatedDiffProb`, `IsProbOneTruncatedDiff`, `componentFun`, `cipherBarTheta`,
  `cipherBarThetaSym`, `findImpoDiff2IterDist`, `findImpoDiff2AllDist`.
-/

public section

namespace Papers.arxiv_2407_10056

open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.Probability

/-! ### Bit-string inner products and `𝔽₂`-vector-space bridges -/

/-- Equivalence between `BitString (n + m)` and `BitString n × BitString m` via `fstBits` and
`sndBits`. -/
def pairEquiv (n m : ℕ) : BitString (n + m) ≃ BitString n × BitString m where
  toFun z := (fstBits z, sndBits z)
  invFun p := Fin.append p.1 p.2
  left_inv z := append_fstBits_sndBits z
  right_inv p := Prod.ext (fstBits_append p.1 p.2) (sndBits_append p.1 p.2)

@[simp]
theorem pairEquiv_apply {n m : ℕ} (z : BitString (n + m)) :
    pairEquiv n m z = (fstBits z, sndBits z) := by rfl

@[simp]
theorem pairEquiv_symm_apply {n m : ℕ} (x : BitString n) (y : BitString m) :
    (pairEquiv n m).symm (x, y) = Fin.append x y := by rfl

/-- The `𝔽₂` inner product on `BitString n × BitString m`:
`(a, b) · (c, d) = (a · c) ⊕ (b · d)`. -/
def pairDot {n m : ℕ} (u v : BitString n × BitString m) : Bool :=
  u.1 ⬝ᵥ v.1 + u.2 ⬝ᵥ v.2

theorem pairDot_apply {n m : ℕ} (a c : BitString n) (b d : BitString m) :
    pairDot (a, b) (c, d) = (a ⬝ᵥ c + b ⬝ᵥ d) := by rfl

theorem pairDot_comm {n m : ℕ} (u v : BitString n × BitString m) :
    pairDot u v = pairDot v u := by
  simp only [pairDot, dotProduct_comm]

theorem pairDot_add_left {n m : ℕ} (u₁ u₂ v : BitString n × BitString m) :
    pairDot (u₁ + u₂) v = pairDot u₁ v + pairDot u₂ v := by
  simp only [pairDot, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem pairDot_add_right {n m : ℕ} (u v₁ v₂ : BitString n × BitString m) :
    pairDot u (v₁ + v₂) = pairDot u v₁ + pairDot u v₂ := by
  rw [pairDot_comm, pairDot_add_left, pairDot_comm v₁, pairDot_comm v₂]

@[simp]
theorem pairDot_zero_left {n m : ℕ} (v : BitString n × BitString m) :
    pairDot 0 v = false := by
  simp only [pairDot, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, add_zero]
  rfl

@[simp]
theorem pairDot_zero_right {n m : ℕ} (u : BitString n × BitString m) :
    pairDot u 0 = false := by
  rw [pairDot_comm, pairDot_zero_left]

theorem append_dotProduct_append {n m : ℕ} (a c : BitString n) (b d : BitString m) :
    Fin.append a b ⬝ᵥ Fin.append c d = pairDot (a, b) (c, d) := by
  simp only [dotProduct, pairDot, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem pairEquiv_symm_dotProduct {n m : ℕ} (u v : BitString n × BitString m) :
    (pairEquiv n m).symm u ⬝ᵥ (pairEquiv n m).symm v = pairDot u v :=
  append_dotProduct_append u.1 v.1 u.2 v.2

/-- Canonical additive equivalence between `Bool` (with XOR addition) and `ZMod 2`. -/
def boolAddEquivZMod2 : Bool ≃+ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_add' a b := by cases a <;> cases b <;> rfl

/-- Canonical additive equivalence `BitString n ≃+ (Fin n → ZMod 2)`. -/
def bitStringAddEquivZMod2 (n : ℕ) : BitString n ≃+ (Fin n → ZMod 2) where
  toFun x i := boolAddEquivZMod2 (x i)
  invFun y i := boolAddEquivZMod2.symm (y i)
  left_inv x := funext fun i => boolAddEquivZMod2.left_inv (x i)
  right_inv y := funext fun i => boolAddEquivZMod2.right_inv (y i)
  map_add' x y := funext fun i => boolAddEquivZMod2.map_add (x i) (y i)

/-- Canonical additive equivalence `(BitString n × BitString m) ≃+ (Fin (n + m) → ZMod 2)`. -/
def pairAddEquivZMod2 (n m : ℕ) : (BitString n × BitString m) ≃+ (Fin (n + m) → ZMod 2) where
  toFun p := bitStringAddEquivZMod2 (n + m) ((pairEquiv n m).symm p)
  invFun v := pairEquiv n m ((bitStringAddEquivZMod2 (n + m)).symm v)
  left_inv p := by simp
  right_inv v := by simp
  map_add' p q := by
    ext i
    change boolAddEquivZMod2 (Fin.append (p.1 + q.1) (p.2 + q.2) i) =
      boolAddEquivZMod2 (Fin.append p.1 p.2 i) + boolAddEquivZMod2 (Fin.append q.1 q.2 i)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, Fin.append_left, Pi.add_apply, map_add]
    · rw [Fin.append_right, Fin.append_right, Fin.append_right, Pi.add_apply, map_add]

private theorem bitString_neg_eq {n : ℕ} (x : BitString n) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (BitString.add_self x)

/-! ### Section 2.1–2.2: Quantum Evaluation Oracle and Simon's Algorithm -/

/-- The classical involutive permutation `(x, y) ↦ (x, y ⊕ F x)` underlying the quantum
evaluation unitary `U_F` (`main.tex:114-116`, Eq. 1). -/
def xorOracleEquiv {n m : ℕ} (F : BitString n → BitString m) :
    Equiv.Perm (BitString n × BitString m) where
  toFun p := (p.1, p.2 + F p.1)
  invFun p := (p.1, p.2 + F p.1)
  left_inv p := Prod.ext rfl (BitString.add_cancel_right p.2 (F p.1))
  right_inv p := Prod.ext rfl (BitString.add_cancel_right p.2 (F p.1))

@[simp]
theorem xorOracleEquiv_apply {n m : ℕ} (F : BitString n → BitString m)
    (x : BitString n) (y : BitString m) :
    xorOracleEquiv F (x, y) = (x, y + F x) := by rfl

/-- The unitary operator `U_F : |x⟩|y⟩ ↦ |x⟩|y ⊕ F(x)⟩` on `ℂ^{𝔽₂^n × 𝔽₂^m}`
(`main.tex:114-116`, Eq. 1). -/
noncomputable def xorOracleUnitary {n m : ℕ} (F : BitString n → BitString m) :
    EuclideanSpace ℂ (BitString n × BitString m) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (BitString n × BitString m) where
  toFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (xorOracleEquiv F p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (xorOracleEquiv F) _ _ fun _ => rfl

@[simp]
theorem xorOracleUnitary_apply {n m : ℕ} (F : BitString n → BitString m)
    (ψ : EuclideanSpace ℂ (BitString n × BitString m)) (x : BitString n) (y : BitString m) :
    (xorOracleUnitary F ψ).ofLp (x, y) = ψ.ofLp (x, y + F x) := by rfl

theorem xorOracleUnitary_ket {n m : ℕ} (F : BitString n → BitString m)
    (x : BitString n) (y : BitString m) :
    xorOracleUnitary F (ket (x, y)) = ket (x, y + F x) := by
  ext ⟨x', y'⟩
  simp only [xorOracleUnitary_apply, ket_apply, Prod.mk.injEq]
  by_cases hx : x' = x
  · subst hx
    have hiff : y' + F x' = y ↔ y' = y + F x' := by
      constructor
      · intro h; rw [← h, BitString.add_cancel_right]
      · intro h; rw [h, BitString.add_cancel_right]
    simp [hiff]
  · simp [hx]

/-- Direct reference to `Cslib.QueryComplexity.SimonPromise` (`main.tex:125`). -/
public abbrev simonPromise {n : ℕ} (F : BitString n → BitString n) (s : BitString n) : Prop :=
  Cslib.QueryComplexity.SimonPromise F s

/-- A vector `s ∈ 𝔽₂^n` is a period of `F : 𝔽₂^n → 𝔽₂^m` if `F(x ⊕ s) = F(x)` for all `x`
(`main.tex:178`). -/
def IsPeriod {n m : ℕ} (F : BitString n → BitString m) (s : BitString n) : Prop :=
  ∀ x : BitString n, F (x + s) = F x

theorem isPeriod_iff {n m : ℕ} (F : BitString n → BitString m) (s : BitString n) :
    IsPeriod F s ↔ ∀ x : BitString n, F (x + s) = F x := Iff.rfl

theorem isPeriod_of_simonPromise {n : ℕ} {F : BitString n → BitString n} {s : BitString n}
    (h : simonPromise F s) : IsPeriod F s :=
  fun x => ((h x (x + s)).mpr (Or.inr rfl)).symm

/-- Fraction of inputs `x ∈ 𝔽₂^n` at which `(a, b)` causes a match `F(x) ⊕ F(x ⊕ a) = b`
(`main.tex:244-245`, Eq. 6). -/
noncomputable def matchProb {n m : ℕ} (F : BitString n → BitString m)
    (a : BitString n) (b : BitString m) : ℝ :=
  ((univ.filter fun x : BitString n => F x + F (x + a) = b).card : ℝ) / (2 ^ n : ℝ)

theorem matchProb_nonneg {n m : ℕ} (F : BitString n → BitString m)
    (a : BitString n) (b : BitString m) : 0 ≤ matchProb F a b := by
  unfold matchProb
  positivity

theorem matchProb_le_one {n m : ℕ} (F : BitString n → BitString m)
    (a : BitString n) (b : BitString m) : matchProb F a b ≤ 1 := by
  unfold matchProb
  rw [div_le_one (by positivity)]
  have hcard : (univ.filter fun x : BitString n => F x + F (x + a) = b).card ≤
      Fintype.card (BitString n) := card_filter_le _ _
  rw [BitString.card] at hcard
  exact_mod_cast hcard

/-- The Kaplan–Leurent–Leverrier–Naya-Plasencia relaxation parameter
`ε(F, s) = max_{t ∈ 𝔽₂^n \ {0, s}} Pr_x[F(x ⊕ t) = F(x)]` (`main.tex:165`, Theorem 1). -/
noncomputable def simonEpsilon {n m : ℕ} (F : BitString n → BitString m)
    (s : BitString n) : ℝ :=
  if h : (univ.filter fun t : BitString n => t ≠ 0 ∧ t ≠ s).Nonempty then
    (univ.filter fun t : BitString n => t ≠ 0 ∧ t ≠ s).sup' h fun t => matchProb F t 0
  else 0

theorem simonEpsilon_nonneg {n m : ℕ} (F : BitString n → BitString m) (s : BitString n) :
    0 ≤ simonEpsilon F s := by
  unfold simonEpsilon
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    exact (matchProb_nonneg F t 0).trans (le_sup' (fun u => matchProb F u 0) ht)
  · exact le_rfl

theorem matchProb_zero_le_simonEpsilon {n m : ℕ} (F : BitString n → BitString m)
    (s t : BitString n) (ht0 : t ≠ 0) (hts : t ≠ s) :
    matchProb F t 0 ≤ simonEpsilon F s := by
  have ht : t ∈ univ.filter fun u : BitString n => u ≠ 0 ∧ u ≠ s := by simp [ht0, hts]
  unfold simonEpsilon
  split_ifs with h
  · exact le_sup' (fun u => matchProb F u 0) ht
  · exact absurd ⟨t, ht⟩ h

/-- Step 1 of Simon's subroutine (`main.tex:131`):
`(H^{⊗ n} ⊗ I_m)|0^n⟩|0^m⟩`. -/
noncomputable def simonStep1State {n m : ℕ} :
    EuclideanSpace ℂ (BitString n × BitString m) :=
  hadamardTransform (Equiv.refl (BitString n × BitString m)) (ket (0, 0))

/-- Step 2 of Simon's subroutine (`main.tex:136`):
`U_F (H^{⊗ n} ⊗ I_m)|0^n⟩|0^m⟩`. -/
noncomputable def simonStep2State {n m : ℕ} (F : BitString n → BitString m) :
    EuclideanSpace ℂ (BitString n × BitString m) :=
  xorOracleUnitary F simonStep1State

/-- Deferred-measurement final state of Simon's subroutine (`main.tex:128-150`):
`(H^{⊗ n} ⊗ I_m) U_F (H^{⊗ n} ⊗ I_m)|0^n⟩|0^m⟩`. -/
noncomputable def simonDeferredState {n m : ℕ} (F : BitString n → BitString m) :
    EuclideanSpace ℂ (BitString n × BitString m) :=
  hadamardTransform (Equiv.refl (BitString n × BitString m)) (simonStep2State F)

theorem norm_simonStep1State {n m : ℕ} : ‖(simonStep1State (n := n) (m := m))‖ = 1 := by
  simp [simonStep1State, norm_ket]

theorem norm_simonStep2State {n m : ℕ} (F : BitString n → BitString m) :
    ‖simonStep2State F‖ = 1 := by
  simp [simonStep2State, norm_simonStep1State]

theorem norm_simonDeferredState {n m : ℕ} (F : BitString n → BitString m) :
    ‖simonDeferredState F‖ = 1 := by
  simp [simonDeferredState, norm_simonStep2State]

/-- Outcome distribution of `γ ∈ 𝔽₂^n` from one execution of Simon's subroutine
(`main.tex:128-150`). -/
noncomputable def simonSubroutineDist {n m : ℕ} (F : BitString n → BitString m) :
    PMF (BitString n) :=
  (Cslib.Quantum.measure (simonDeferredState F) (norm_simonDeferredState F)).map Prod.fst

/-- Distribution of `k` independent samples `(γ⁽¹⁾, …, γ⁽ᵏ⁾)` from Simon's subroutine. -/
noncomputable def simonSampleDist {n m : ℕ} (F : BitString n → BitString m) (k : ℕ) :
    PMF (Fin k → BitString n) :=
  PMF.iid (simonSubroutineDist F) k

/-- The solution space `{t ∈ 𝔽₂^n | ∀ i, γ⁽ⁱ⁾ · t = 0}` of a homogeneous linear system over
`𝔽₂^n` (`main.tex:152`). -/
def orthogonalSubgroup {n k : ℕ} (γs : Fin k → BitString n) : AddSubgroup (BitString n) where
  carrier := {t : BitString n | ∀ i : Fin k, γs i ⬝ᵥ t = false}
  zero_mem' := fun _ => by rw [dotProduct_zero]; rfl
  add_mem' {x y} hx hy i := by rw [dotProduct_add, hx i, hy i]; rfl
  neg_mem' {x} hx i := by rw [bitString_neg_eq]; exact hx i

theorem mem_orthogonalSubgroup_iff {n k : ℕ} (γs : Fin k → BitString n) (t : BitString n) :
    t ∈ orthogonalSubgroup γs ↔ ∀ i : Fin k, γs i ⬝ᵥ t = false := Iff.rfl

/-- Distribution of the solution space output by `k` runs of Simon's subroutine. -/
noncomputable def simonOutputDist {n m : ℕ} (F : BitString n → BitString m) (k : ℕ) :
    PMF (AddSubgroup (BitString n)) :=
  (simonSampleDist F k).map orthogonalSubgroup

/-! ### Section 2.3: Linear Structures and Linear Structure Space -/

/-- `(a, b) ∈ 𝔽₂^n × 𝔽₂^m` is a linear structure duad of `F : 𝔽₂^n → 𝔽₂^m` if
`F(x ⊕ a) ⊕ F(x) = b` for all `x ∈ 𝔽₂^n` (`main.tex:172-178`, Definition 1 & Eq. 2). -/
def IsLinearStructureDuad {n m : ℕ} (F : BitString n → BitString m)
    (a : BitString n) (b : BitString m) : Prop :=
  ∀ x : BitString n, F (x + a) + F x = b

theorem isLinearStructureDuad_iff {n m : ℕ} (F : BitString n → BitString m)
    (a : BitString n) (b : BitString m) :
    IsLinearStructureDuad F a b ↔ ∀ x : BitString n, F (x + a) + F x = b := Iff.rfl

/-- **Definition 1** (`main.tex:172-177`): `a ∈ 𝔽₂^n` is a linear structure of `F : 𝔽₂^n → 𝔽₂^m`
if `F(x ⊕ a) ⊕ F(x)` is constant in `x`. -/
def IsLinearStructure {n m : ℕ} (F : BitString n → BitString m) (a : BitString n) : Prop :=
  ∃ b : BitString m, IsLinearStructureDuad F a b

theorem isLinearStructure_iff {n m : ℕ} (F : BitString n → BitString m) (a : BitString n) :
    IsLinearStructure F a ↔ ∃ b : BitString m, ∀ x : BitString n, F (x + a) + F x = b := Iff.rfl

theorem isLinearStructureDuad_zero_iff_isPeriod {n m : ℕ}
    (F : BitString n → BitString m) (a : BitString n) :
    IsLinearStructureDuad F a 0 ↔ IsPeriod F a := by
  constructor
  · intro h x
    have hx := h x
    calc F (x + a) = F (x + a) + F x + F x := (BitString.add_cancel_right _ _).symm
      _ = 0 + F x := by rw [hx]
      _ = F x := zero_add _
  · intro h x
    rw [h x, BitString.add_self]

/-- `(u, v)` makes a *match* of `F` at `x` if `F(x) ⊕ F(u ⊕ x) = v` (`main.tex:185`). -/
def IsMatch {n m : ℕ} (F : BitString n → BitString m)
    (x : BitString n) (u : BitString n) (v : BitString m) : Prop :=
  F x + F (u + x) = v

theorem isMatch_iff {n m : ℕ} (F : BitString n → BitString m)
    (x u : BitString n) (v : BitString m) :
    IsMatch F x u v ↔ F x + F (u + x) = v := Iff.rfl

theorem isLinearStructureDuad_iff_forall_isMatch {n m : ℕ}
    (F : BitString n → BitString m) (a : BitString n) (b : BitString m) :
    IsLinearStructureDuad F a b ↔ ∀ x : BitString n, IsMatch F x a b := by
  constructor <;> intro h x
  · simpa only [IsMatch, add_comm] using h x
  · simpa only [IsMatch, add_comm] using h x

/-- The linear structure space `L_F` of `F : 𝔽₂^n → 𝔽₂^m` as an additive subgroup of
`𝔽₂^n × 𝔽₂^m` (`main.tex:178-182`, `main.tex:194`). -/
def linearStructureSpace {n m : ℕ} (F : BitString n → BitString m) :
    AddSubgroup (BitString n × BitString m) where
  carrier := {p : BitString n × BitString m | IsLinearStructureDuad F p.1 p.2}
  zero_mem' := fun x => by simp [BitString.add_self]
  add_mem' {p q} hp hq x := by
    change F (x + (p.1 + q.1)) + F x = p.2 + q.2
    have h1 := hq (x + p.1)
    have h2 := hp x
    calc F (x + (p.1 + q.1)) + F x
        = (F (x + p.1 + q.1) + F (x + p.1)) + (F (x + p.1) + F x) := by
            rw [add_assoc, ← add_assoc (F (x + p.1)), BitString.add_self, zero_add, add_assoc]
      _ = q.2 + p.2 := by rw [h1, h2]
      _ = p.2 + q.2 := add_comm _ _
  neg_mem' {p} hp := by
    have hneg : -p = p := Prod.ext (bitString_neg_eq p.1) (bitString_neg_eq p.2)
    rw [hneg]
    exact hp

theorem mem_linearStructureSpace_iff {n m : ℕ} (F : BitString n → BitString m)
    (p : BitString n × BitString m) :
    p ∈ linearStructureSpace F ↔ ∀ x : BitString n, F (x + p.1) + F x = p.2 := Iff.rfl

instance instDecidableMemLinearStructureSpace {n m : ℕ}
    (F : BitString n → BitString m) :
    DecidablePred (· ∈ linearStructureSpace F) :=
  fun p => decidable_of_iff (∀ x : BitString n, F (x + p.1) + F x = p.2)
    (mem_linearStructureSpace_iff F p).symm

/-- `L_F` realized directly as a `ZMod 2`-linear subspace (`Submodule`) of `𝔽₂^{n+m}`
(`main.tex:182`). -/
def linearStructureSubmodule {n m : ℕ} (F : BitString n → BitString m) :
    Submodule (ZMod 2) (Fin (n + m) → ZMod 2) where
  carrier := {v | (pairAddEquivZMod2 n m).symm v ∈ linearStructureSpace F}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq, map_add]
    exact (linearStructureSpace F).add_mem hv hw
  smul_mem' c v hv := by
    fin_cases c
    · change (pairAddEquivZMod2 n m).symm ((0 : ZMod 2) • v) ∈ linearStructureSpace F
      rw [zero_smul, map_zero]
      exact (linearStructureSpace F).zero_mem
    · change (pairAddEquivZMod2 n m).symm ((1 : ZMod 2) • v) ∈ linearStructureSpace F
      rw [one_smul]
      exact hv

theorem mem_linearStructureSubmodule_iff {n m : ℕ} (F : BitString n → BitString m)
    (v : Fin (n + m) → ZMod 2) :
    v ∈ linearStructureSubmodule F ↔
      (pairAddEquivZMod2 n m).symm v ∈ linearStructureSpace F := Iff.rfl

/-- The auxiliary function `G(x, y) = F(x) ⊕ y` (`main.tex:197-200`, Eq. 3). -/
def findStructG {n m : ℕ} (F : BitString n → BitString m)
    (p : BitString n × BitString m) : BitString m :=
  F p.1 + p.2

theorem findStructG_apply {n m : ℕ} (F : BitString n → BitString m)
    (x : BitString n) (y : BitString m) :
    findStructG F (x, y) = F x + y := by rfl

theorem findStructG_period_iff {n m : ℕ} (F : BitString n → BitString m)
    (a : BitString n) (b : BitString m) :
    (∀ x y, findStructG F (x + a, y + b) = findStructG F (x, y)) ↔
      (a, b) ∈ linearStructureSpace F := by
  constructor
  · intro h x
    have h0 := h x 0
    simp only [findStructG_apply, zero_add, add_zero] at h0
    calc F (x + a) + F x = F (x + a) + (F (x + a) + b) := by rw [h0]
      _ = b := BitString.add_cancel_left _ _
  · intro h x y
    simp only [findStructG_apply]
    have hx := h x
    calc F (x + a) + (y + b) = F (x + a) + (y + (F (x + a) + F x)) := by rw [hx]
      _ = F (x + a) + F (x + a) + (F x + y) := by abel
      _ = F x + y := by rw [BitString.add_self, zero_add]

/-! ### Section 3.1: `FindStruct` Quantum States, Parameter `θ(F)`, and Distributions -/

/-- The finite set of pairs `(a, b) ∈ 𝔽₂^n × 𝔽₂^m` outside the linear structure space `L_F`. -/
def nonLinearStructureDuads {n m : ℕ} (F : BitString n → BitString m) :
    Finset (BitString n × BitString m) :=
  univ.filter fun p => p ∉ linearStructureSpace F

theorem mem_nonLinearStructureDuads_iff {n m : ℕ} (F : BitString n → BitString m)
    (p : BitString n × BitString m) :
    p ∈ nonLinearStructureDuads F ↔ p ∉ linearStructureSpace F := by
  simp [nonLinearStructureDuads]

/-- The parameter `θ(F) = max_{(a, b) ∉ L_F} Pr_x[F(x) ⊕ F(x ⊕ a) = b]` (`main.tex:243-246`,
Eq. 6). Returns `0` in the degenerate `m = 0` case where `L_F = 𝔽₂^n × 𝔽₂^0`. -/
noncomputable def findStructTheta {n m : ℕ} (F : BitString n → BitString m) : ℝ :=
  if h : (nonLinearStructureDuads F).Nonempty then
    (nonLinearStructureDuads F).sup' h fun p => matchProb F p.1 p.2
  else 0

theorem findStructTheta_nonneg {n m : ℕ} (F : BitString n → BitString m) :
    0 ≤ findStructTheta F := by
  unfold findStructTheta
  split_ifs with h
  · rw [le_sup'_iff]
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp, matchProb_nonneg F p.1 p.2⟩
  · exact le_rfl

theorem matchProb_le_findStructTheta {n m : ℕ} (F : BitString n → BitString m)
    {p : BitString n × BitString m} (hp : p ∉ linearStructureSpace F) :
    matchProb F p.1 p.2 ≤ findStructTheta F := by
  have hmem : p ∈ nonLinearStructureDuads F := (mem_nonLinearStructureDuads_iff F p).mpr hp
  unfold findStructTheta
  split_ifs with h
  · rw [le_sup'_iff]
    exact ⟨p, hmem, le_rfl⟩
  · exact absurd ⟨p, hmem⟩ h

theorem matchProb_lt_one_of_notMem {n m : ℕ} (F : BitString n → BitString m)
    {p : BitString n × BitString m} (hp : p ∉ linearStructureSpace F) :
    matchProb F p.1 p.2 < 1 := by
  unfold matchProb
  rw [div_lt_one (by positivity)]
  rw [mem_linearStructureSpace_iff] at hp
  push Not at hp
  obtain ⟨x₀, hx₀⟩ := hp
  have hlt : (univ.filter fun x : BitString n => F x + F (x + p.1) = p.2).card <
      (univ : Finset (BitString n)).card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩)
    intro heq
    have hmem : x₀ ∈ univ.filter fun x : BitString n => F x + F (x + p.1) = p.2 := by
      rw [heq]; exact mem_univ x₀
    simp only [mem_filter, mem_univ, true_and] at hmem
    exact hx₀ (by rw [add_comm]; exact hmem)
  rw [card_univ, BitString.card] at hlt
  exact_mod_cast hlt

theorem findStructTheta_lt_one {n m : ℕ} (F : BitString n → BitString m) :
    findStructTheta F < 1 := by
  unfold findStructTheta
  split_ifs with h
  · rw [sup'_lt_iff]
    intro p hp
    exact matchProb_lt_one_of_notMem F ((mem_nonLinearStructureDuads_iff F p).mp hp)
  · norm_num

/-- Register-splitting equivalence for `FindStruct`: `(BitString n × BitString m) × BitString m`
equivalently viewed as `BitString (n + m) × BitString m` so `Cslib.Quantum.hadamardTransform`
applies directly to the first two registers. -/
def findStructRegEquiv (n m : ℕ) :
    ((BitString n × BitString m) × BitString m) ≃ BitString (n + m) × BitString m :=
  Equiv.prodCongr (pairEquiv n m).symm (Equiv.refl (BitString m))

/-- Step 2 of `FindStruct` (`main.tex:216`):
`|Ψ₁⟩ = 2^{-(n+m)/2} ∑_{x,y} |x⟩|y⟩|0^m⟩`. -/
noncomputable def findStructStep1State {n m : ℕ} :
    EuclideanSpace ℂ ((BitString n × BitString m) × BitString m) :=
  hadamardTransform (findStructRegEquiv n m) (ket ((0, 0), 0))

/-- Step 3 of `FindStruct` (`main.tex:218`): apply `U_F` to registers 1 and 3, yielding
`|Ψ₂⟩ = 2^{-(n+m)/2} ∑_{x,y} |x⟩|y⟩|F(x)⟩`. -/
noncomputable def findStructStep2State {n m : ℕ} (F : BitString n → BitString m) :
    EuclideanSpace ℂ ((BitString n × BitString m) × BitString m) :=
  WithLp.toLp 2 fun p => findStructStep1State.ofLp ((p.1.1, p.1.2), p.2 + F p.1.1)

/-- Step 4 of `FindStruct` (`main.tex:219`): apply `m` CNOT gates from register 2 to register 3,
yielding `|Ψ₃⟩ = 2^{-(n+m)/2} ∑_{x,y} |x⟩|y⟩|F(x) ⊕ y⟩`. -/
noncomputable def findStructStep3State {n m : ℕ} (F : BitString n → BitString m) :
    EuclideanSpace ℂ ((BitString n × BitString m) × BitString m) :=
  WithLp.toLp 2 fun p => (findStructStep2State F).ofLp ((p.1.1, p.1.2), p.2 + p.1.2)

/-- The fiber `S_z = {(x, y) ∈ 𝔽₂^n × 𝔽₂^m | F(x) ⊕ y = z}` (`main.tex:222`, Eq. 4). -/
def findStructFiber {n m : ℕ} (F : BitString n → BitString m) (z : BitString m) :
    Finset (BitString n × BitString m) :=
  univ.filter fun p => F p.1 + p.2 = z

theorem mem_findStructFiber_iff {n m : ℕ} (F : BitString n → BitString m)
    (z : BitString m) (p : BitString n × BitString m) :
    p ∈ findStructFiber F z ↔ F p.1 + p.2 = z := by
  simp [findStructFiber]

/-- State `|Ψ₃⟩` with the rightmost register placed first for `Cslib.Quantum.postMeasure`. -/
noncomputable def findStructStep3Swapped {n m : ℕ} (F : BitString n → BitString m) :
    EuclideanSpace ℂ (BitString m × (BitString n × BitString m)) :=
  WithLp.toLp 2 fun p => (findStructStep3State F).ofLp (p.2, p.1)

/-- Step 5 post-measurement state of registers 1–2 upon observing `z ∈ 𝔽₂^m` on register 3
(`main.tex:220-222`, Eq. 4), defined via `Cslib.Quantum.postMeasure`. -/
noncomputable def findStructPostState {n m : ℕ} (F : BitString n → BitString m)
    (z : BitString m) : EuclideanSpace ℂ (BitString n × BitString m) :=
  postMeasure z (findStructStep3Swapped F)

/-- Step 6 state after applying `H^{⊗(n+m)}` to the post-measurement state (`main.tex:223-225`). -/
noncomputable def findStructStep6State {n m : ℕ} (F : BitString n → BitString m)
    (z : BitString m) : EuclideanSpace ℂ (BitString n × BitString m) :=
  hadamardTransform ((pairEquiv n m).symm.trans (Equiv.prodUnique (BitString (n + m)) Unit).symm)
    (findStructPostState F z)

/-- Deferred-measurement state `(H^{⊗(n+m)} ⊗ I_m)|Ψ₃⟩` (`main.tex:697-704`). -/
noncomputable def findStructDeferredState {n m : ℕ} (F : BitString n → BitString m) :
    EuclideanSpace ℂ ((BitString n × BitString m) × BitString m) :=
  hadamardTransform (findStructRegEquiv n m) (findStructStep3State F)

theorem norm_findStructStep1State {n m : ℕ} :
    ‖(findStructStep1State (n := n) (m := m))‖ = 1 := by
  simp [findStructStep1State, norm_ket]

theorem norm_findStructStep2State {n m : ℕ} (F : BitString n → BitString m) :
    ‖findStructStep2State F‖ = 1 := by
  let e : Equiv.Perm ((BitString n × BitString m) × BitString m) :=
    { toFun := fun p => ((p.1.1, p.1.2), p.2 + F p.1.1)
      invFun := fun p => ((p.1.1, p.1.2), p.2 + F p.1.1)
      left_inv := fun ⟨⟨x, y⟩, z⟩ => by simp [BitString.add_cancel_right]
      right_inv := fun ⟨⟨x, y⟩, z⟩ => by simp [BitString.add_cancel_right] }
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  change ∑ p, ‖findStructStep1State.ofLp (e p)‖ ^ 2 = 1
  rw [Fintype.sum_equiv e _ (fun p => ‖findStructStep1State.ofLp p‖ ^ 2) (fun _ => rfl),
    ← EuclideanSpace.norm_sq_eq, norm_findStructStep1State, one_pow]

theorem norm_findStructStep3State {n m : ℕ} (F : BitString n → BitString m) :
    ‖findStructStep3State F‖ = 1 := by
  let e : Equiv.Perm ((BitString n × BitString m) × BitString m) :=
    { toFun := fun p => ((p.1.1, p.1.2), p.2 + p.1.2)
      invFun := fun p => ((p.1.1, p.1.2), p.2 + p.1.2)
      left_inv := fun ⟨⟨x, y⟩, z⟩ => by simp [BitString.add_cancel_right]
      right_inv := fun ⟨⟨x, y⟩, z⟩ => by simp [BitString.add_cancel_right] }
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  change ∑ p, ‖(findStructStep2State F).ofLp (e p)‖ ^ 2 = 1
  rw [Fintype.sum_equiv e _ (fun p => ‖(findStructStep2State F).ofLp p‖ ^ 2) (fun _ => rfl),
    ← EuclideanSpace.norm_sq_eq, norm_findStructStep2State, one_pow]

theorem norm_findStructDeferredState {n m : ℕ} (F : BitString n → BitString m) :
    ‖findStructDeferredState F‖ = 1 := by
  simp [findStructDeferredState, norm_findStructStep3State]

/-- Distribution of one vector `γ = (γ₁, γ₂) ∈ 𝔽₂^n × 𝔽₂^m` output by the `FindStruct`
subroutine (`main.tex:215-226`). -/
noncomputable def findStructSubroutineDist {n m : ℕ} (F : BitString n → BitString m) :
    PMF (BitString n × BitString m) :=
  (Cslib.Quantum.measure (findStructDeferredState F)
    (norm_findStructDeferredState F)).map Prod.fst

/-- Distribution of `c(n + m)` i.i.d. samples `(γ⁽¹⁾, …, γ⁽ᶜ⁽ⁿ⁺ᵐ⁾⁾)` in Algorithm `FindStruct`
(`main.tex:215-226`). -/
noncomputable def findStructSampleDist {n m : ℕ} (F : BitString n → BitString m) (c : ℕ) :
    PMF (Fin (c * (n + m)) → BitString n × BitString m) :=
  PMF.iid (findStructSubroutineDist F) (c * (n + m))

/-- The solution space `L = {(x, y) ∈ 𝔽₂^n × 𝔽₂^m | ∀ i, γ⁽ⁱ⁾ · (x, y) = 0}` of Eq. (5)
(`main.tex:234-237`). -/
def pairOrthogonalSubgroup {n m k : ℕ}
    (γs : Fin k → BitString n × BitString m) : AddSubgroup (BitString n × BitString m) where
  carrier := {p | ∀ i : Fin k, pairDot (γs i) p = false}
  zero_mem' := fun _ => pairDot_zero_right _
  add_mem' {u v} hu hv i := by rw [pairDot_add_right, hu i, hv i]; rfl
  neg_mem' {u} hu i := by
    have hneg : -u = u := Prod.ext (bitString_neg_eq u.1) (bitString_neg_eq u.2)
    rw [hneg]
    exact hu i

theorem mem_pairOrthogonalSubgroup_iff {n m k : ℕ}
    (γs : Fin k → BitString n × BitString m) (p : BitString n × BitString m) :
    p ∈ pairOrthogonalSubgroup γs ↔ ∀ i : Fin k, pairDot (γs i) p = false := Iff.rfl

/-- Distribution of the solution space `L` output by Algorithm `FindStruct` on `F` with parameter
`c` (`main.tex:204-239`). -/
noncomputable def findStructOutputDist {n m : ℕ} (F : BitString n → BitString m) (c : ℕ) :
    PMF (AddSubgroup (BitString n × BitString m)) :=
  (findStructSampleDist F c).map pairOrthogonalSubgroup

/-! ### Section 3.2: Block Ciphers, Impossible Differentials, and `FindImpoDiff` -/

/-- A general `r`-round keyed block cipher with key length `m` and block size `n`: each round
`j : Fin r` is a keyed permutation `E_j(k, ·)` on `BitString n` (allowing arbitrary key schedules)
(`main.tex:267-278`). -/
@[ext]
structure RoundBlockCipher (m n r : ℕ) where
  /-- The `j`-th round keyed permutation on `BitString n`. -/
  round : Fin r → BitString m → Equiv.Perm (BitString n)

/-- Compose rounds `0, 1, …, t - 1` of a `RoundBlockCipher` for key `k`. -/
def RoundBlockCipher.prefixPerm {m n r : ℕ} (E : RoundBlockCipher m n r) :
    (t : ℕ) → t ≤ r → BitString m → Equiv.Perm (BitString n)
  | 0, _, _ => Equiv.refl (BitString n)
  | t + 1, ht, k =>
      (E.prefixPerm t (Nat.le_of_succ_le ht) k).trans (E.round ⟨t, ht⟩ k)

/-- Compose rounds `a, a + 1, …, b - 1` of a `RoundBlockCipher` for key `k`. -/
def RoundBlockCipher.slicePerm {m n r : ℕ} (E : RoundBlockCipher m n r) (a : ℕ) :
    (b : ℕ) → b ≤ r → BitString m → Equiv.Perm (BitString n)
  | 0, _, _ => Equiv.refl (BitString n)
  | b + 1, hb, k =>
      if a ≤ b then
        (E.slicePerm a b (Nat.le_of_succ_le hb) k).trans (E.round ⟨b, hb⟩ k)
      else
        Equiv.refl (BitString n)

theorem RoundBlockCipher.slicePerm_of_le {m n r : ℕ} (E : RoundBlockCipher m n r)
    (a b : ℕ) (hb : b ≤ r) (hab : b ≤ a) (k : BitString m) :
    E.slicePerm a b hb k = Equiv.refl (BitString n) := by
  cases b with
  | zero => rfl
  | succ b' =>
    simp only [slicePerm]
    split_ifs with h
    · omega
    · rfl

theorem RoundBlockCipher.prefixPerm_trans_slicePerm {m n r : ℕ} (E : RoundBlockCipher m n r)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ r) (k : BitString m) :
    (E.prefixPerm a (hab.trans hb) k).trans (E.slicePerm a b hb k) = E.prefixPerm b hb k := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    ext x; rfl
  | succ b' ih =>
    by_cases hle : a ≤ b'
    · simp only [slicePerm, hle, ↓reduceIte, prefixPerm]
      rw [← Equiv.trans_assoc, ih hle (Nat.le_of_succ_le hb)]
    · obtain rfl : a = b' + 1 := by omega
      rw [E.slicePerm_of_le (b' + 1) (b' + 1) hb le_rfl k]
      ext x; rfl

/-- The full `r`-round encryption permutation `E_k⁽ʳ⁾` (`main.tex:267`). -/
def RoundBlockCipher.fullPerm {m n r : ℕ} (E : RoundBlockCipher m n r)
    (k : BitString m) : Equiv.Perm (BitString n) :=
  E.prefixPerm r le_rfl k

/-- The trailing `r - r₁` rounds `E_k⁽ʳ²⁾` in the split `E⁽ʳ⁾ = E⁽ʳ²⁾ ∘ E⁽ʳ¹⁾` (`main.tex:271`). -/
def RoundBlockCipher.suffixPerm {m n r : ℕ} (E : RoundBlockCipher m n r)
    (r₁ : ℕ) (k : BitString m) : Equiv.Perm (BitString n) :=
  E.slicePerm r₁ r le_rfl k

theorem RoundBlockCipher.fullPerm_apply {m n r : ℕ} (E : RoundBlockCipher m n r)
    {r₁ : ℕ} (hr₁ : r₁ ≤ r) (k : BitString m) (x : BitString n) :
    E.fullPerm k x = E.suffixPerm r₁ k (E.prefixPerm r₁ hr₁ k x) := by
  have h := E.prefixPerm_trans_slicePerm r₁ r hr₁ le_rfl k
  exact (Equiv.congr_fun h x).symm

/-- View a keyed permutation family `P : BitString m → Equiv.Perm (BitString n)` as a Boolean
function `𝔽₂^{m+n} → 𝔽₂^n` (`main.tex:288-293`). -/
def keyedPermAsFun {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n)) :
    BitString (m + n) → BitString n :=
  fun z => P (fstBits z) (sndBits z)

/-- View the inverse keyed permutation family `(P k)⁻¹` as a Boolean function
`𝔽₂^{m+n} → 𝔽₂^n` (`main.tex:271`, `main.tex:325`). -/
def keyedPermInvAsFun {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n)) :
    BitString (m + n) → BitString n :=
  fun z => (P (fstBits z)).symm (sndBits z)

@[simp]
theorem keyedPermAsFun_append {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n))
    (k : BitString m) (x : BitString n) :
    keyedPermAsFun P (Fin.append k x) = P k x := by
  simp [keyedPermAsFun]

@[simp]
theorem keyedPermInvAsFun_append {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n))
    (k : BitString m) (x : BitString n) :
    keyedPermInvAsFun P (Fin.append k x) = (P k).symm x := by
  simp [keyedPermInvAsFun]

/-- An iterated `r`-round block cipher whose round function `E` is repeated `r` times
(`main.tex:267`, `main.tex:351`). -/
@[ext]
structure IteratedBlockCipher (m n r : ℕ) where
  /-- The round permutation `E_k` on `BitString n`. -/
  round : BitString m → Equiv.Perm (BitString n)

/-- Convert an `IteratedBlockCipher` to a `RoundBlockCipher` with identical rounds. -/
def IteratedBlockCipher.toRoundBlockCipher {m n r : ℕ}
    (E : IteratedBlockCipher m n r) : RoundBlockCipher m n r :=
  ⟨fun _ => E.round⟩

/-- The `t`-round reduced encryption permutation `(E_k)^t` of an iterated cipher. -/
def IteratedBlockCipher.reducedPerm {m n r : ℕ} (E : IteratedBlockCipher m n r)
    (t : ℕ) (k : BitString m) : Equiv.Perm (BitString n) :=
  (E.round k) ^ t

theorem IteratedBlockCipher.prefixPerm_eq_reducedPerm {m n r : ℕ}
    (E : IteratedBlockCipher m n r) (t : ℕ) (ht : t ≤ r) (k : BitString m) :
    E.toRoundBlockCipher.prefixPerm t ht k = E.reducedPerm t k := by
  induction t with
  | zero => rfl
  | succ t' ih =>
    ext x i
    rw [RoundBlockCipher.prefixPerm, Equiv.trans_apply, ih (Nat.le_of_succ_le ht)]
    simp only [toRoundBlockCipher, reducedPerm, pow_succ', Equiv.Perm.mul_apply]

theorem IteratedBlockCipher.slicePerm_eq_reducedPerm {m n r : ℕ}
    (E : IteratedBlockCipher m n r) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ r) (k : BitString m) :
    E.toRoundBlockCipher.slicePerm a b hb k = E.reducedPerm (b - a) k := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    rfl
  | succ b' ih =>
    by_cases hle : a ≤ b'
    · have hsub : b' + 1 - a = (b' - a) + 1 := by omega
      ext x i
      rw [RoundBlockCipher.slicePerm, ite_eq_left_of_eq_true _ _ (eq_true hle), Equiv.trans_apply,
        ih hle (Nat.le_of_succ_le hb), hsub]
      simp only [toRoundBlockCipher, reducedPerm, pow_succ', Equiv.Perm.mul_apply]
    · obtain rfl : a = b' + 1 := by omega
      rw [E.toRoundBlockCipher.slicePerm_of_le (b' + 1) (b' + 1) hb le_rfl k, Nat.sub_self]
      rfl

theorem IteratedBlockCipher.suffixPerm_eq_reducedPerm {m n r : ℕ}
    (E : IteratedBlockCipher m n r) {r₁ : ℕ} (hr₁ : r₁ ≤ r) (k : BitString m) :
    E.toRoundBlockCipher.suffixPerm r₁ k = E.reducedPerm (r - r₁) k :=
  E.slicePerm_eq_reducedPerm r₁ r hr₁ le_rfl k

/-- `(Δx, Δy)` is a probability-1 differential of keyed map `P : BitString m → BitString n →
BitString d` (`main.tex:274-275`, `main.tex:303`). -/
def IsProbOneDiff {m n d : ℕ} (P : BitString m → BitString n → BitString d)
    (Δx : BitString n) (Δy : BitString d) : Prop :=
  ∀ (k : BitString m) (x : BitString n), P k (x + Δx) + P k x = Δy

theorem isProbOneDiff_iff {m n d : ℕ} (P : BitString m → BitString n → BitString d)
    (Δx : BitString n) (Δy : BitString d) :
    IsProbOneDiff P Δx Δy ↔ ∀ (k : BitString m) (x : BitString n), P k (x + Δx) + P k x = Δy :=
  Iff.rfl

/-- `(α, β)` is an impossible differential of keyed cipher `E : BitString m → BitString n →
BitString n` (`main.tex:269`). -/
def IsImpoDiff {m n : ℕ} (E : BitString m → BitString n → BitString n)
    (α β : BitString n) : Prop :=
  ∀ (k : BitString m) (x : BitString n), E k x + E k (α + x) ≠ β

theorem isImpoDiff_iff {m n : ℕ} (E : BitString m → BitString n → BitString n)
    (α β : BitString n) :
    IsImpoDiff E α β ↔ ∀ (k : BitString m) (x : BitString n), E k x + E k (α + x) ≠ β :=
  Iff.rfl

/-- Valid split indices `1 ≤ r₁ ≤ r - 1` represented as `Fin (r - 1)` shifted by `1`. -/
def splitIndex {r : ℕ} (j : Fin (r - 1)) : ℕ := j.1 + 1

theorem splitIndex_pos {r : ℕ} (j : Fin (r - 1)) : 1 ≤ splitIndex j :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem splitIndex_lt {r : ℕ} (j : Fin (r - 1)) : splitIndex j < r := by
  have hj := j.2
  unfold splitIndex
  omega

theorem splitIndex_le {r : ℕ} (j : Fin (r - 1)) : splitIndex j ≤ r :=
  le_of_lt (splitIndex_lt j)

/-- The parameter `Θ(E⁽ʳ⁾) = max { θ(E⁽ᵗ⁾) | 1 ≤ t ≤ r - 1 }` for an iterated cipher
(`main.tex:351`). -/
noncomputable def cipherTheta {m n r : ℕ} (E : IteratedBlockCipher m n r) : ℝ :=
  if h : (univ : Finset (Fin (r - 1))).Nonempty then
    univ.sup' h fun j => findStructTheta (keyedPermAsFun (E.reducedPerm (splitIndex j)))
  else 0

/-- Split-aware parameter `Θ_split(E⁽ʳ⁾)` for a general round-dependent (key-scheduled) cipher,
bounding both prefix subciphers `E⁽ʳ¹⁾` and suffix subciphers `E⁽ʳ²⁾`. -/
noncomputable def cipherSplitTheta {m n r : ℕ} (E : RoundBlockCipher m n r) : ℝ :=
  if h : (univ : Finset (Fin (r - 1))).Nonempty then
    univ.sup' h fun j =>
      max (findStructTheta (keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j))))
        (findStructTheta (keyedPermAsFun (E.suffixPerm (splitIndex j))))
  else 0

/-- Restriction of a `FindStruct` solution space `L ⊆ 𝔽₂^{m+n} × 𝔽₂^d` to zero key difference
`k = 0^m` (`main.tex:321-329`, Eq. 7–8). -/
def zeroKeyDiffSlice {m n d : ℕ} (L : AddSubgroup (BitString (m + n) × BitString d)) :
    Set (BitString n × BitString d) :=
  {p | (Fin.append (0 : BitString m) p.1, p.2) ∈ L}

theorem mem_zeroKeyDiffSlice_iff {m n d : ℕ}
    (L : AddSubgroup (BitString (m + n) × BitString d))
    (Δx : BitString n) (Δy : BitString d) :
    (Δx, Δy) ∈ zeroKeyDiffSlice L ↔ (Fin.append (0 : BitString m) Δx, Δy) ∈ L := Iff.rfl

/-- Pairs `(Δx₁, Δx₂)` output by the inner loop of Algorithm `FindImpoDiff` (or `FindImpoDiff2`)
given solution spaces `L₁, L₂` (`main.tex:337-343`, `main.tex:479-485`). -/
def missInTheMiddlePairs {m n d : ℕ}
    (L₁ L₂ : AddSubgroup (BitString (m + n) × BitString d)) :
    Set (BitString n × BitString n) :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ∃ Δy₁ Δy₂ : BitString d,
    (p.1, Δy₁) ∈ zeroKeyDiffSlice L₁ ∧ (p.2, Δy₂) ∈ zeroKeyDiffSlice L₂ ∧ Δy₁ ≠ Δy₂}

theorem mem_missInTheMiddlePairs_iff {m n d : ℕ}
    (L₁ L₂ : AddSubgroup (BitString (m + n) × BitString d))
    (Δx₁ Δx₂ : BitString n) :
    (Δx₁, Δx₂) ∈ missInTheMiddlePairs L₁ L₂ ↔
      Δx₁ ≠ 0 ∧ Δx₂ ≠ 0 ∧ ∃ Δy₁ Δy₂ : BitString d,
        (Fin.append (0 : BitString m) Δx₁, Δy₁) ∈ L₁ ∧
        (Fin.append (0 : BitString m) Δx₂, Δy₂) ∈ L₂ ∧ Δy₁ ≠ Δy₂ := Iff.rfl

/-- Distribution of the output set of pairs `(Δx₁, Δx₂)` produced by iteration `r₁ = splitIndex j`
of Algorithm `FindImpoDiff` (`main.tex:307-346`). -/
noncomputable def findImpoDiffSplitDist {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) : PMF (Set (BitString n × BitString n)) :=
  (findStructOutputDist (keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j))) c).bind
    fun L₁ =>
      (findStructOutputDist (keyedPermInvAsFun (E.suffixPerm (splitIndex j))) c).map
        fun L₂ => missInTheMiddlePairs L₁ L₂

/-- Distribution of the full output set (union over all splits `r₁ = 1, …, r - 1`) of Algorithm
`FindImpoDiff` (`main.tex:307-346`). -/
noncomputable def findImpoDiffAllDist {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) : PMF (Set (BitString n × BitString n)) :=
  (PMF.piFin (fun j : Fin (r - 1) => findImpoDiffSplitDist E c j)).map
    fun outs => ⋃ j : Fin (r - 1), outs j

/-! ### Section 4.1: Truncated Differentials and Algorithm `FindImpoDiff2` -/

/-- A truncated difference in `{0, 1, *}^n`, canonically represented via
`Cslib.BitString.PartialAssignment (Fin n)` (`none` = `*`, `some false` = `0`,
`some true` = `1`) (`main.tex:424-431`). -/
public abbrev TruncatedDiff (n : ℕ) : Type :=
  Cslib.BitString.PartialAssignment (Fin n)

/-- The set `Ω_α = {Δx ∈ 𝔽₂^n | Δx ∼ α}` of full differences coinciding with a truncated
difference `α` (`main.tex:426-431`). -/
def truncatedSet {n : ℕ} (α : TruncatedDiff n) : Finset (BitString n) :=
  univ.filter fun Δx => α.Agrees Δx

theorem mem_truncatedSet_iff {n : ℕ} (α : TruncatedDiff n) (Δx : BitString n) :
    Δx ∈ truncatedSet α ↔ α.Agrees Δx := by
  simp [truncatedSet]

theorem truncatedSet_nonempty {n : ℕ} (α : TruncatedDiff n) :
    (truncatedSet α).Nonempty :=
  ⟨α.fill 0, (mem_truncatedSet_iff α _).mpr (PartialAssignment.agrees_fill α 0)⟩

/-- Two truncated differences `α, α' ∈ {0, 1, *}^n` *contradict* if there is a bit index `i`
where both are determined and distinct (`main.tex:431`). -/
def TruncatedContradict {n : ℕ} (α α' : TruncatedDiff n) : Prop :=
  ∃ (i : Fin n) (b₁ b₂ : Bool), α i = some b₁ ∧ α' i = some b₂ ∧ b₁ ≠ b₂

theorem truncatedContradict_iff {n : ℕ} (α α' : TruncatedDiff n) :
    TruncatedContradict α α' ↔
      ∃ (i : Fin n) (b₁ b₂ : Bool), α i = some b₁ ∧ α' i = some b₂ ∧ b₁ ≠ b₂ := Iff.rfl

/-- Exact conditional probability `Pr_{k, x, Δx ∈ Ω_α}[E_k(x ⊕ Δx) ⊕ E_k(x) ∈ Ω_β]` of a
truncated differential `(α, β)` (`main.tex:433-437`). -/
noncomputable def truncatedDiffProb {m n : ℕ}
    (E : BitString m → BitString n → BitString n)
    (α β : TruncatedDiff n) : ℝ :=
  (((univ ×ˢ univ ×ˢ truncatedSet α).filter fun t : BitString m × BitString n × BitString n =>
    (E t.1 (t.2.1 + t.2.2) + E t.1 t.2.1) ∈ truncatedSet β).card : ℝ) /
      ((2 ^ m * 2 ^ n * (truncatedSet α).card : ℕ) : ℝ)

/-- `(α, β)` is a probability-1 truncated differential of `E` (`main.tex:438`). -/
def IsProbOneTruncatedDiff {m n : ℕ}
    (E : BitString m → BitString n → BitString n)
    (α β : TruncatedDiff n) : Prop :=
  ∀ (k : BitString m) (x : BitString n) (Δx : BitString n),
    Δx ∈ truncatedSet α → (E k (x + Δx) + E k x) ∈ truncatedSet β

/-- The `i`-th 1-bit component function `E[i] : 𝔽₂^{m+n} → 𝔽₂¹` (`main.tex:440-443`). -/
def componentFun {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n))
    (i : Fin n) : BitString (m + n) → BitString 1 :=
  fun z _ => P (fstBits z) (sndBits z) i

/-- The `i`-th 1-bit component function `E⁻¹[i] : 𝔽₂^{m+n} → 𝔽₂¹` of the inverse cipher
(`main.tex:444`, `main.tex:467`). -/
def componentInvFun {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n))
    (i : Fin n) : BitString (m + n) → BitString 1 :=
  fun z _ => (P (fstBits z)).symm (sndBits z) i

@[simp]
theorem componentFun_append {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n))
    (i : Fin n) (k : BitString m) (x : BitString n) (u : Fin 1) :
    componentFun P i (Fin.append k x) u = P k x i := by
  simp [componentFun]

@[simp]
theorem componentInvFun_append {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n))
    (i : Fin n) (k : BitString m) (x : BitString n) (u : Fin 1) :
    componentInvFun P i (Fin.append k x) u = (P k).symm x i := by
  simp [componentInvFun]

/-- The literal forward-only component parameter
`Θ̄(E⁽ʳ⁾) = max { θ(E⁽ᵗ⁾[i]) | 1 ≤ t ≤ r - 1, 1 ≤ i ≤ n }` defined in `main.tex:501`. -/
noncomputable def cipherBarTheta {m n r : ℕ} (E : IteratedBlockCipher m n r) : ℝ :=
  if h : (univ : Finset (Fin (r - 1) × Fin n)).Nonempty then
    univ.sup' h fun p => findStructTheta (componentFun (E.reducedPerm (splitIndex p.1)) p.2)
  else 0

/-- The symmetric component parameter `Θ̄_sym(E⁽ʳ⁾)` bounding both forward prefix components
`E⁽ʳ¹⁾[i]` and backward inverse suffix components `(E⁽ʳ²⁾)⁻¹[i]` across all splits and bit
positions (repairing `main.tex:501` for Theorem 4). -/
noncomputable def cipherBarThetaSym {m n r : ℕ} (E : RoundBlockCipher m n r) : ℝ :=
  if h : (univ : Finset (Fin (r - 1) × Fin n)).Nonempty then
    univ.sup' h fun p =>
      max (findStructTheta (componentFun (E.prefixPerm (splitIndex p.1) (splitIndex_le p.1)) p.2))
        (findStructTheta (componentInvFun (E.suffixPerm (splitIndex p.1)) p.2))
  else 0

/-- Distribution of the output pairs `(Δx₁, Δx₂)` produced by iteration `(r₁, i)` of Algorithm
`FindImpoDiff2` (`main.tex:447-489`). -/
noncomputable def findImpoDiff2IterDist {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) (i : Fin n) : PMF (Set (BitString n × BitString n)) :=
  (findStructOutputDist (componentFun (E.prefixPerm (splitIndex j) (splitIndex_le j)) i) c).bind
    fun L₁ =>
      (findStructOutputDist (componentInvFun (E.suffixPerm (splitIndex j)) i) c).map
        fun L₂ => missInTheMiddlePairs L₁ L₂

/-- Distribution of the full output set (union over all `1 ≤ r₁ ≤ r - 1` and `i : Fin n`) of
Algorithm `FindImpoDiff2` (`main.tex:447-489`). -/
noncomputable def findImpoDiff2AllDist {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) : PMF (Set (BitString n × BitString n)) :=
  (PMF.pi (fun p : Fin (r - 1) × Fin n => findImpoDiff2IterDist E c p.1 p.2)).map
    fun outs => ⋃ p : Fin (r - 1) × Fin n, outs p

/-! ### Semantic API Lemmas for Downstream Modules -/

theorem matchProb_eq_card_div {n m : ℕ} (F : BitString n → BitString m)
    (a : BitString n) (b : BitString m) :
    matchProb F a b =
      ((univ.filter fun x : BitString n => F x + F (x + a) = b).card : ℝ) / (2 ^ n : ℝ) := by
  rfl

theorem matchProb_eq_one_iff {n m : ℕ} (F : BitString n → BitString m)
    (a : BitString n) (b : BitString m) :
    matchProb F a b = 1 ↔ (a, b) ∈ linearStructureSpace F := by
  constructor
  · intro h
    by_contra hnot
    have hlt : matchProb F a b < 1 := matchProb_lt_one_of_notMem F (p := (a, b)) hnot
    linarith
  · intro h
    unfold matchProb
    have hfilt : (univ.filter fun x : BitString n => F x + F (x + a) = b) = univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, iff_true]
      rw [add_comm]
      exact (mem_linearStructureSpace_iff F (a, b)).mp h x
    rw [hfilt, card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

theorem findStructTheta_le_iff {n m : ℕ} (F : BitString n → BitString m) {e₀ : ℝ}
    (he₀ : 0 ≤ e₀) :
    findStructTheta F ≤ e₀ ↔
      ∀ p : BitString n × BitString m, p ∉ linearStructureSpace F → matchProb F p.1 p.2 ≤ e₀ := by
  constructor
  · intro h p hp
    exact (matchProb_le_findStructTheta F hp).trans h
  · intro h
    unfold findStructTheta
    split_ifs with hne
    · rw [sup'_le_iff]
      intro p hp
      exact h p ((mem_nonLinearStructureDuads_iff F p).mp hp)
    · exact he₀

theorem simonStep1State_apply {n m : ℕ} (x : BitString n) (y : BitString m) :
    (simonStep1State (n := n) (m := m)).ofLp (x, y) =
      if y = 0 then (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) else 0 := by
  unfold simonStep1State
  rw [hadamardTransform_ket]
  have h0 : (0 : Bool) = false := rfl
  simp only [Equiv.refl_apply, Fintype.card_fin, zero_dotProduct, h0, signVal_false,
    Complex.ofReal_one, mul_one]
  by_cases hy : y = 0
  · simp [hy]
  · simp [hy, Ne.symm hy]

theorem simonStep2State_apply {n m : ℕ} (F : BitString n → BitString m)
    (x : BitString n) (y : BitString m) :
    (simonStep2State F).ofLp (x, y) =
      if F x = y then (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) else 0 := by
  unfold simonStep2State
  rw [xorOracleUnitary_apply, simonStep1State_apply]
  have hiff : y + F x = 0 ↔ F x = y := by
    constructor
    · intro h
      calc F x = 0 + F x := (zero_add _).symm
        _ = (y + F x) + F x := by rw [h]
        _ = y := BitString.add_cancel_right _ _
    · intro h; rw [h, BitString.add_self]
  simp [hiff]

theorem simonDeferredState_apply {n m : ℕ} (F : BitString n → BitString m)
    (γ : BitString n) (z : BitString m) :
    (simonDeferredState F).ofLp (γ, z) =
      (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ x : BitString n, if F x = z then ((signVal (x ⬝ᵥ γ) : ℝ) : ℂ) else 0 := by
  unfold simonDeferredState
  rw [hadamardTransform_apply]
  simp only [Equiv.refl_apply, Equiv.refl_symm, Fintype.card_fin, simonStep2State_apply]
  have hsqrt : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← hsqrt, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem simonSubroutineDist_apply {n m : ℕ} (F : BitString n → BitString m) (γ : BitString n) :
    simonSubroutineDist F γ =
      ENNReal.ofReal (∑ z : BitString m, ‖(simonDeferredState F).ofLp (γ, z)‖ ^ 2) := by
  unfold simonSubroutineDist
  rw [measure_map_fst_apply, EuclideanSpace.norm_sq_eq]
  simp only [condState_apply]

theorem simonSampleDist_eq {n m : ℕ} (F : BitString n → BitString m) (k : ℕ) :
    simonSampleDist F k = PMF.iid (simonSubroutineDist F) k := by rfl

theorem simonOutputDist_eq {n m : ℕ} (F : BitString n → BitString m) (k : ℕ) :
    simonOutputDist F k = (simonSampleDist F k).map orthogonalSubgroup := by rfl

@[simp]
theorem findStructRegEquiv_apply {n m : ℕ} (x : BitString n) (y z : BitString m) :
    findStructRegEquiv n m ((x, y), z) = (Fin.append x y, z) := by rfl

@[simp]
theorem findStructRegEquiv_symm_apply {n m : ℕ} (u : BitString (n + m)) (z : BitString m) :
    (findStructRegEquiv n m).symm (u, z) = ((fstBits u, sndBits u), z) := by rfl

theorem findStructStep1State_apply {n m : ℕ} (x : BitString n) (y z : BitString m) :
    (findStructStep1State (n := n) (m := m)).ofLp ((x, y), z) =
      if z = 0 then (((Real.sqrt (2 ^ (n + m)))⁻¹ : ℝ) : ℂ) else 0 := by
  unfold findStructStep1State
  rw [hadamardTransform_ket]
  have hzero : Fin.append (0 : BitString n) (0 : BitString m) = 0 := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  have h0 : (0 : Bool) = false := rfl
  simp only [findStructRegEquiv_apply, hzero, Fintype.card_fin, zero_dotProduct, h0,
    signVal_false, Complex.ofReal_one, mul_one]
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, Ne.symm hz]

theorem findStructStep2State_apply {n m : ℕ} (F : BitString n → BitString m)
    (x : BitString n) (y z : BitString m) :
    (findStructStep2State F).ofLp ((x, y), z) =
      if F x = z then (((Real.sqrt (2 ^ (n + m)))⁻¹ : ℝ) : ℂ) else 0 := by
  change findStructStep1State.ofLp ((x, y), z + F x) = _
  rw [findStructStep1State_apply]
  have hiff : z + F x = 0 ↔ F x = z := by
    constructor
    · intro h
      calc F x = 0 + F x := (zero_add _).symm
        _ = (z + F x) + F x := by rw [h]
        _ = z := BitString.add_cancel_right _ _
    · intro h; rw [h, BitString.add_self]
  simp [hiff]

theorem findStructStep3State_apply {n m : ℕ} (F : BitString n → BitString m)
    (x : BitString n) (y z : BitString m) :
    (findStructStep3State F).ofLp ((x, y), z) =
      if F x + y = z then (((Real.sqrt (2 ^ (n + m)))⁻¹ : ℝ) : ℂ) else 0 := by
  change (findStructStep2State F).ofLp ((x, y), z + y) = _
  rw [findStructStep2State_apply]
  have hiff : F x = z + y ↔ F x + y = z := by
    constructor
    · intro h; rw [h, BitString.add_cancel_right]
    · intro h; rw [← h, BitString.add_cancel_right]
  simp [hiff]

theorem findStructStep3Swapped_apply {n m : ℕ} (F : BitString n → BitString m)
    (z : BitString m) (p : BitString n × BitString m) :
    (findStructStep3Swapped F).ofLp (z, p) = (findStructStep3State F).ofLp (p, z) := by rfl

theorem findStructPostState_eq {n m : ℕ} (F : BitString n → BitString m) (z : BitString m) :
    findStructPostState F z = postMeasure z (findStructStep3Swapped F) := by rfl

theorem findStructStep6State_apply {n m : ℕ} (F : BitString n → BitString m)
    (z : BitString m) (γ : BitString n × BitString m) :
    (findStructStep6State F z).ofLp γ =
      (((Real.sqrt (2 ^ (n + m)))⁻¹ : ℝ) : ℂ) *
        ∑ p : BitString n × BitString m,
          ((signVal (pairDot p γ) : ℝ) : ℂ) * (findStructPostState F z).ofLp p := by
  unfold findStructStep6State
  rw [hadamardTransform_apply]
  simp only [Equiv.trans_apply, Equiv.prodUnique_symm_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.prodUnique_apply, Fintype.card_fin]
  congr 1
  refine Fintype.sum_equiv (pairEquiv n m) _ _ fun u => ?_
  have hdot : u ⬝ᵥ (pairEquiv n m).symm γ = pairDot (pairEquiv n m u) γ := by
    rw [← pairEquiv_symm_dotProduct (pairEquiv n m u) γ, Equiv.symm_apply_apply]
  rw [hdot]

theorem norm_findStructStep6State_eq_norm_post {n m : ℕ} (F : BitString n → BitString m)
    (z : BitString m) :
    ‖findStructStep6State F z‖ = ‖findStructPostState F z‖ := by
  simp [findStructStep6State]

theorem findStructDeferredState_apply {n m : ℕ} (F : BitString n → BitString m)
    (γ : BitString n × BitString m) (z : BitString m) :
    (findStructDeferredState F).ofLp (γ, z) =
      (((2 ^ (n + m) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ p : BitString n × BitString m,
          if F p.1 + p.2 = z then ((signVal (pairDot p γ) : ℝ) : ℂ) else 0 := by
  rcases γ with ⟨γ₁, γ₂⟩
  unfold findStructDeferredState
  rw [hadamardTransform_apply]
  simp only [findStructRegEquiv_apply, findStructRegEquiv_symm_apply, Fintype.card_fin,
    findStructStep3State_apply]
  have hsqrt : (((Real.sqrt (2 ^ (n + m)))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 ^ (n + m)))⁻¹ : ℝ) : ℂ) = (((2 ^ (n + m) : ℝ)⁻¹ : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← hsqrt, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (pairEquiv n m) _ _ fun u => ?_
  have hdot : u ⬝ᵥ Fin.append γ₁ γ₂ = pairDot (pairEquiv n m u) (γ₁, γ₂) := by
    rw [← pairEquiv_symm_dotProduct (pairEquiv n m u) (γ₁, γ₂), Equiv.symm_apply_apply,
      pairEquiv_symm_apply]
  rw [hdot]
  simp only [pairEquiv_apply]
  split_ifs <;> ring

theorem findStructSubroutineDist_apply {n m : ℕ} (F : BitString n → BitString m)
    (γ : BitString n × BitString m) :
    findStructSubroutineDist F γ =
      ENNReal.ofReal (∑ z : BitString m, ‖(findStructDeferredState F).ofLp (γ, z)‖ ^ 2) := by
  unfold findStructSubroutineDist
  rw [measure_map_fst_apply, EuclideanSpace.norm_sq_eq]
  simp only [condState_apply]

theorem findStructSampleDist_eq {n m : ℕ} (F : BitString n → BitString m) (c : ℕ) :
    findStructSampleDist F c = PMF.iid (findStructSubroutineDist F) (c * (n + m)) := by rfl

theorem findStructOutputDist_eq {n m : ℕ} (F : BitString n → BitString m) (c : ℕ) :
    findStructOutputDist F c = (findStructSampleDist F c).map pairOrthogonalSubgroup := by rfl

theorem splitIndex_eq {r : ℕ} (j : Fin (r - 1)) : splitIndex j = j.1 + 1 := by rfl

theorem IteratedBlockCipher.toRoundBlockCipher_round {m n r : ℕ}
    (E : IteratedBlockCipher m n r) (j : Fin r) :
    E.toRoundBlockCipher.round j = E.round := by rfl

theorem IteratedBlockCipher.reducedPerm_eq {m n r : ℕ}
    (E : IteratedBlockCipher m n r) (t : ℕ) (k : BitString m) :
    E.reducedPerm t k = (E.round k) ^ t := by rfl

theorem RoundBlockCipher.fullPerm_eq {m n r : ℕ} (E : RoundBlockCipher m n r) (k : BitString m) :
    E.fullPerm k = E.prefixPerm r le_rfl k := by rfl

theorem findStructTheta_le_cipherTheta {m n r : ℕ} (E : IteratedBlockCipher m n r)
    (j : Fin (r - 1)) :
    findStructTheta (keyedPermAsFun (E.reducedPerm (splitIndex j))) ≤ cipherTheta E := by
  unfold cipherTheta
  split_ifs with h
  · rw [le_sup'_iff]
    exact ⟨j, mem_univ j, le_rfl⟩
  · exact absurd ⟨j, mem_univ j⟩ h

theorem prefix_theta_le_cipherSplitTheta {m n r : ℕ} (E : RoundBlockCipher m n r)
    (j : Fin (r - 1)) :
    findStructTheta (keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j))) ≤
      cipherSplitTheta E := by
  unfold cipherSplitTheta
  split_ifs with h
  · rw [le_sup'_iff]
    exact ⟨j, mem_univ j, le_max_left _ _⟩
  · exact absurd ⟨j, mem_univ j⟩ h

theorem suffix_theta_le_cipherSplitTheta {m n r : ℕ} (E : RoundBlockCipher m n r)
    (j : Fin (r - 1)) :
    findStructTheta (keyedPermAsFun (E.suffixPerm (splitIndex j))) ≤ cipherSplitTheta E := by
  unfold cipherSplitTheta
  split_ifs with h
  · rw [le_sup'_iff]
    exact ⟨j, mem_univ j, le_max_right _ _⟩
  · exact absurd ⟨j, mem_univ j⟩ h

theorem keyedPermInvAsFun_eq {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n)) :
    keyedPermInvAsFun P = keyedPermAsFun (fun k => (P k).symm) := by rfl

theorem componentInvFun_eq {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n)) (i : Fin n) :
    componentInvFun P i = componentFun (fun k => (P k).symm) i := by rfl

theorem cipherSplitTheta_le_iff {m n r : ℕ} (E : RoundBlockCipher m n r) {e₀ : ℝ}
    (he₀ : 0 ≤ e₀) :
    cipherSplitTheta E ≤ e₀ ↔
      ∀ j : Fin (r - 1),
        findStructTheta (keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j))) ≤ e₀ ∧
        findStructTheta (keyedPermAsFun (E.suffixPerm (splitIndex j))) ≤ e₀ := by
  constructor
  · intro h j
    exact ⟨(prefix_theta_le_cipherSplitTheta E j).trans h,
      (suffix_theta_le_cipherSplitTheta E j).trans h⟩
  · intro h
    unfold cipherSplitTheta
    split_ifs with hne
    · rw [sup'_le_iff]
      intro j _
      exact max_le (h j).1 (h j).2
    · exact he₀

theorem cipherTheta_nonneg {m n r : ℕ} (E : IteratedBlockCipher m n r) : 0 ≤ cipherTheta E := by
  unfold cipherTheta
  split_ifs with h
  · rw [le_sup'_iff]
    obtain ⟨j, hj⟩ := h
    exact ⟨j, hj, findStructTheta_nonneg _⟩
  · exact le_rfl

theorem findStructTheta_le_cipherBarTheta {m n r : ℕ} (E : IteratedBlockCipher m n r)
    (j : Fin (r - 1)) (i : Fin n) :
    findStructTheta (componentFun (E.reducedPerm (splitIndex j)) i) ≤ cipherBarTheta E := by
  unfold cipherBarTheta
  split_ifs with h
  · rw [le_sup'_iff]
    exact ⟨(j, i), mem_univ (j, i), le_rfl⟩
  · exact absurd ⟨(j, i), mem_univ (j, i)⟩ h

theorem cipherBarTheta_le_iff {m n r : ℕ} (E : IteratedBlockCipher m n r) {e₀ : ℝ}
    (he₀ : 0 ≤ e₀) :
    cipherBarTheta E ≤ e₀ ↔
      ∀ (j : Fin (r - 1)) (i : Fin n),
        findStructTheta (componentFun (E.reducedPerm (splitIndex j)) i) ≤ e₀ := by
  constructor
  · intro h j i
    exact (findStructTheta_le_cipherBarTheta E j i).trans h
  · intro h
    unfold cipherBarTheta
    split_ifs with hne
    · rw [sup'_le_iff]
      intro p _
      exact h p.1 p.2
    · exact he₀

theorem cipherTheta_le_iff {m n r : ℕ} (E : IteratedBlockCipher m n r) {e₀ : ℝ}
    (he₀ : 0 ≤ e₀) :
    cipherTheta E ≤ e₀ ↔
      ∀ (j : Fin (r - 1)),
        findStructTheta (keyedPermAsFun (E.reducedPerm (splitIndex j))) ≤ e₀ := by
  constructor
  · intro h j
    exact (findStructTheta_le_cipherTheta E j).trans h
  · intro h
    unfold cipherTheta
    split_ifs with hne
    · rw [sup'_le_iff]
      intro j _
      exact h j
    · exact he₀

theorem prefix_comp_theta_le_cipherBarThetaSym {m n r : ℕ} (E : RoundBlockCipher m n r)
    (j : Fin (r - 1)) (i : Fin n) :
    findStructTheta (componentFun (E.prefixPerm (splitIndex j) (splitIndex_le j)) i) ≤
      cipherBarThetaSym E := by
  unfold cipherBarThetaSym
  split_ifs with h
  · rw [le_sup'_iff]
    exact ⟨(j, i), mem_univ (j, i), le_max_left _ _⟩
  · exact absurd ⟨(j, i), mem_univ (j, i)⟩ h

theorem suffix_inv_comp_theta_le_cipherBarThetaSym {m n r : ℕ} (E : RoundBlockCipher m n r)
    (j : Fin (r - 1)) (i : Fin n) :
    findStructTheta (componentInvFun (E.suffixPerm (splitIndex j)) i) ≤
      cipherBarThetaSym E := by
  unfold cipherBarThetaSym
  split_ifs with h
  · rw [le_sup'_iff]
    exact ⟨(j, i), mem_univ (j, i), le_max_right _ _⟩
  · exact absurd ⟨(j, i), mem_univ (j, i)⟩ h

theorem findImpoDiffSplitDist_eq {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) :
    findImpoDiffSplitDist E c j =
      (findStructOutputDist (keyedPermAsFun (E.prefixPerm (splitIndex j) (splitIndex_le j))) c).bind
        fun L₁ =>
          (findStructOutputDist (keyedPermInvAsFun (E.suffixPerm (splitIndex j))) c).map
            fun L₂ => missInTheMiddlePairs L₁ L₂ := by rfl

theorem findImpoDiffAllDist_eq {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    findImpoDiffAllDist E c =
      (PMF.piFin (fun j : Fin (r - 1) => findImpoDiffSplitDist E c j)).map
        fun outs => ⋃ j : Fin (r - 1), outs j := by rfl

theorem findImpoDiff2IterDist_eq {m n r : ℕ} (E : RoundBlockCipher m n r)
    (c : ℕ) (j : Fin (r - 1)) (i : Fin n) :
    findImpoDiff2IterDist E c j i =
      (findStructOutputDist (componentFun (E.prefixPerm (splitIndex j) (splitIndex_le j)) i) c).bind
        fun L₁ =>
          (findStructOutputDist (componentInvFun (E.suffixPerm (splitIndex j)) i) c).map
            fun L₂ => missInTheMiddlePairs L₁ L₂ := by rfl

theorem findImpoDiff2AllDist_eq {m n r : ℕ} (E : RoundBlockCipher m n r) (c : ℕ) :
    findImpoDiff2AllDist E c =
      (PMF.pi (fun p : Fin (r - 1) × Fin n => findImpoDiff2IterDist E c p.1 p.2)).map
        fun outs => ⋃ p : Fin (r - 1) × Fin n, outs p := by rfl

theorem truncatedDiffProb_eq {m n : ℕ}
    (E : BitString m → BitString n → BitString n) (α β : TruncatedDiff n) :
    truncatedDiffProb E α β =
      (((univ ×ˢ univ ×ˢ truncatedSet α).filter fun t : BitString m × BitString n × BitString n =>
        (E t.1 (t.2.1 + t.2.2) + E t.1 t.2.1) ∈ truncatedSet β).card : ℝ) /
          ((2 ^ m * 2 ^ n * (truncatedSet α).card : ℕ) : ℝ) := by rfl

theorem isProbOneTruncatedDiff_iff {m n : ℕ}
    (E : BitString m → BitString n → BitString n) (α β : TruncatedDiff n) :
    IsProbOneTruncatedDiff E α β ↔
      ∀ (k : BitString m) (x : BitString n) (Δx : BitString n),
        Δx ∈ truncatedSet α → (E k (x + Δx) + E k x) ∈ truncatedSet β := Iff.rfl

theorem simonEpsilon_le_iff {n m : ℕ} (F : BitString n → BitString m) (s : BitString n)
    {e₀ : ℝ} (he₀ : 0 ≤ e₀) :
    simonEpsilon F s ≤ e₀ ↔
      ∀ t : BitString n, t ≠ 0 → t ≠ s → matchProb F t 0 ≤ e₀ := by
  constructor
  · intro h t ht0 hts
    exact (matchProb_zero_le_simonEpsilon F s t ht0 hts).trans h
  · intro h
    unfold simonEpsilon
    split_ifs with hne
    · rw [sup'_le_iff]
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      exact h t ht.1 ht.2
    · exact he₀

theorem cipherBarThetaSym_le_iff {m n r : ℕ} (E : RoundBlockCipher m n r) {e₀ : ℝ}
    (he₀ : 0 ≤ e₀) :
    cipherBarThetaSym E ≤ e₀ ↔
      ∀ (j : Fin (r - 1)) (i : Fin n),
        findStructTheta (componentFun (E.prefixPerm (splitIndex j) (splitIndex_le j)) i) ≤ e₀ ∧
        findStructTheta (componentInvFun (E.suffixPerm (splitIndex j)) i) ≤ e₀ := by
  constructor
  · intro h j i
    exact ⟨(prefix_comp_theta_le_cipherBarThetaSym E j i).trans h,
      (suffix_inv_comp_theta_le_cipherBarThetaSym E j i).trans h⟩
  · intro h
    unfold cipherBarThetaSym
    split_ifs with hne
    · rw [sup'_le_iff]
      intro p _
      exact max_le (h p.1 p.2).1 (h p.1 p.2).2
    · exact he₀

theorem keyedPermAsFun_apply {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n))
    (z : BitString (m + n)) :
    keyedPermAsFun P z = P (fstBits z) (sndBits z) := by rfl

theorem componentFun_apply {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n))
    (i : Fin n) (z : BitString (m + n)) (u : Fin 1) :
    componentFun P i z u = P (fstBits z) (sndBits z) i := by rfl

theorem componentInvFun_apply {m n : ℕ} (P : BitString m → Equiv.Perm (BitString n))
    (i : Fin n) (z : BitString (m + n)) (u : Fin 1) :
    componentInvFun P i z u = (P (fstBits z)).symm (sndBits z) i := by rfl

end Papers.arxiv_2407_10056
