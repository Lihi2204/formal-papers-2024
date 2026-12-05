module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.FermionFock
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Papers.arxiv_2403_18141.LaurentKernel

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Basic.Real.ConjExponents
import TauCeti.Combinatorics.Young.Diagram

/-!
# Semi-Infinite Wedge Fock Space, Fermionic CAR, Boson Modes, and Energy

This module formalizes the semi-infinite wedge Hilbert space
$\Lambda^{\frac{\infty}{2}}(\mathbb{Z}')$ over $\mathbb{C}$ on `LaurentSeries.MayaState`, its
dictionary with half-integer particle sets $\mathbb{Z}' = \mathbb{Z} + 1/2$, the fermionic
creation/annihilation operators $\psi_k, \psi_k^*$, their adjoints and canonical anticommutation
relations (CAR), the charge operator $C$, the shift operator $R$, the bosonic Heisenberg modes
$\alpha_n$ together with their commutator relations with $\alpha_m$, $\psi_i$, $\psi_j^*$, and
the grand-canonical energy `mayaEnergy` from Pierre Lazag's *The 2D Toda lattice hierarchy for
multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`, Sections 4.1--4.2).

## Main declarations

* `Papers.«arxiv-2403.18141».halfIntToSite`, `Papers.«arxiv-2403.18141».mayaMem`,
  `Papers.«arxiv-2403.18141».MayaChargeSector`, `Papers.«arxiv-2403.18141».chargeVacuum`:
  bijection between $\mathbb{Z}' = \mathbb{Z} + 1/2$ and `LaurentSeries.MayaState` sites,
  charge sectors $\Lambda_n(\mathbb{Z}')$, and charge-$n$ vacua $v_n$.
* `Papers.«arxiv-2403.18141».WedgeHilbert`, `Papers.«arxiv-2403.18141».wedgeBasis`,
  `Papers.«arxiv-2403.18141».vacuumVec`, `Papers.«arxiv-2403.18141».youngVec`,
  `Papers.«arxiv-2403.18141».fockToHilbert`, `Papers.«arxiv-2403.18141».fockPairing`:
  Hilbert space $\ell^2(\Lambda(\mathbb{Z}'), \mathbb{C})$, canonical embedding from
  `LaurentSeries.FermionFock ℂ`, and symmetric $\mathbb{C}$-bilinear pairing.
* `Papers.«arxiv-2403.18141».psiEnd`, `Papers.«arxiv-2403.18141».psiStarEnd`,
  `Papers.«arxiv-2403.18141».psiCLM`, `Papers.«arxiv-2403.18141».psiStarCLM`:
  algebraic and bounded Hilbert-space fermionic operators $\psi_k, \psi_k^*$, adjointness
  `(psiCLM k).adjoint = psiStarCLM k`, projections, and CAR identities.
* `Papers.«arxiv-2403.18141».chargeEnd`, `Papers.«arxiv-2403.18141».shiftMaya`,
  `Papers.«arxiv-2403.18141».shiftEnd`, `Papers.«arxiv-2403.18141».shiftEquiv`,
  `Papers.«arxiv-2403.18141».shiftCLM`, `Papers.«arxiv-2403.18141».alphaEnd`:
  charge operator $C$, shift $R$, bosonic operators $\alpha_n$, Heisenberg and mode-vertex
  commutation relations, and shift invariance.
* `Papers.«arxiv-2403.18141».mayaEnergy`: nonnegative energy of Maya states, exact formulas on
  charged vacua and shifted Young diagrams, and degree shift by `-n` under `alphaEnd n`.

## Source correspondence

* Section 4.1 (`2D_Toda_mult._schur._main_1_.tex:394--420`): `halfIntToSite`, `mayaMem`,
  `MayaChargeSector`, `chargeVacuum`, `WedgeHilbert`, `wedgeBasis`, `vacuumVec`, `youngVec`.
* Section 4.2 (`2D_Toda_mult._schur._main_1_.tex:422--490`, `eq:defpsi`, `eq:defpsi*`):
  `psiEnd`, `psiStarEnd`, `psiCLM`, `psiStarCLM`, adjointness, projection identities, CAR
  relations, charge $C$, shift $R$, bosonic modes $\alpha_n$, and Heisenberg/mode commutation
  relations.
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Half-integer Maya dictionary & Fock Hilbert space -/

/-- Exact site bijection between half-integers `k : HalfInt` ($\mathbb{Z}' = \mathbb{Z} + 1/2$)
and `LaurentSeries.MayaState` sites `m : ℤ`, sending `k` to `-k.toInt - 1 = (-k).toInt` so
that positive half-integers `k > 0` map to negative sites `m < 0`. -/
@[expose] def halfIntToSite : HalfInt ≃ ℤ where
  toFun k := (-k).toInt
  invFun m := ⟨-m - 1⟩
  left_inv k := by ext; simp
  right_inv m := by simp

@[grind =] lemma halfIntToSite_apply (k : HalfInt) : halfIntToSite k = -k.toInt - 1 := by
  dsimp [halfIntToSite]; exact HalfInt.neg_toInt k
@[grind =] lemma halfIntToSite_symm_apply (m : ℤ) : halfIntToSite.symm m = ⟨-m - 1⟩ := by rfl
lemma halfIntToSite_neg (k : HalfInt) : halfIntToSite (-k) = k.toInt := by
  simp [halfIntToSite_apply]
lemma halfIntToSite_addInt (k : HalfInt) (n : ℤ) :
    halfIntToSite (k.addInt n) = halfIntToSite k - n := by simp [halfIntToSite_apply]; ring
lemma halfIntToSite_lt_zero_iff (k : HalfInt) :
    halfIntToSite k < 0 ↔ k.isPos := by rw [halfIntToSite_apply, HalfInt.isPos_iff]; omega
lemma halfIntToSite_nonneg_iff (k : HalfInt) :
    0 ≤ halfIntToSite k ↔ ¬k.isPos := by rw [halfIntToSite_apply, HalfInt.isPos_iff]; omega
lemma halfIntToSite_symm_isPos_iff (m : ℤ) :
    (halfIntToSite.symm m).isPos ↔ m < 0 := by
  rw [HalfInt.isPos_iff, halfIntToSite_symm_apply]; change 0 ≤ -m - 1 ↔ m < 0; omega
lemma halfIntToSite_lt_iff {k l : HalfInt} :
    halfIntToSite k < halfIntToSite l ↔ l < k := by
  rw [halfIntToSite_apply, halfIntToSite_apply, ← HalfInt.toInt_lt_toInt]; omega
lemma halfIntToSite_le_iff {k l : HalfInt} :
    halfIntToSite k ≤ halfIntToSite l ↔ l ≤ k := by
  rw [halfIntToSite_apply, halfIntToSite_apply, ← HalfInt.toInt_le_toInt]; omega

/-- Half-integer membership predicate for a Maya state `S` at `k : HalfInt`. -/
def mayaMem (S : LaurentSeries.MayaState) (k : HalfInt) : Bool := S.occ (halfIntToSite k)
lemma mayaMem_def (S : LaurentSeries.MayaState) (k : HalfInt) :
    mayaMem S k = S.occ (halfIntToSite k) := by rfl

/-- Characterization of occupied half-integers `mayaMem S k = true` via `S.neg` and `S.holes`. -/
@[grind =] theorem mayaMem_iff (S : LaurentSeries.MayaState) (k : HalfInt) :
    mayaMem S k = true ↔ (k.isPos ∧ halfIntToSite k ∈ S.neg) ∨
      (¬k.isPos ∧ halfIntToSite k ∉ S.holes) := by
  rw [mayaMem_def, S.occ_iff, halfIntToSite_lt_zero_iff, halfIntToSite_nonneg_iff]

/-- Characterization of unoccupied half-integers `mayaMem S k = false`. -/
@[grind =] theorem mayaMem_eq_false_iff (S : LaurentSeries.MayaState) (k : HalfInt) :
    mayaMem S k = false ↔ (k.isPos ∧ halfIntToSite k ∉ S.neg) ∨
      (¬k.isPos ∧ halfIntToSite k ∈ S.holes) := by
  rw [mayaMem_def, S.occ_eq_false_iff, halfIntToSite_lt_zero_iff, halfIntToSite_nonneg_iff]

/-- Finite set of occupied positive half-integers `S⁺ = S ∩ ℤ'_{>0}` of a Maya state `S`. -/
def mayaPosFinset (S : LaurentSeries.MayaState) : Finset HalfInt :=
  S.neg.map ⟨halfIntToSite.symm, halfIntToSite.symm.injective⟩

/-- Finite set of missing negative half-integers `S⁻ = ℤ'_{<0} \ S` of a Maya state `S`. -/
def mayaHoleFinset (S : LaurentSeries.MayaState) : Finset HalfInt :=
  S.holes.map ⟨halfIntToSite.symm, halfIntToSite.symm.injective⟩

/-- Membership characterization for the positive particle finset `mayaPosFinset S`. -/
@[grind =] theorem mem_mayaPosFinset_iff (S : LaurentSeries.MayaState) (k : HalfInt) :
    k ∈ mayaPosFinset S ↔ k.isPos ∧ mayaMem S k = true := by
  simp only [mayaPosFinset, Finset.mem_map, Function.Embedding.coeFn_mk, mayaMem_iff]
  refine ⟨fun ⟨m, hm, hmk⟩ ↦ ?_, fun ⟨hk, h⟩ ↦ ?_⟩
  · subst hmk; have hm0 := (halfIntToSite_symm_isPos_iff m).mpr (S.neg_lt m hm)
    exact ⟨hm0, Or.inl ⟨hm0, by simpa using hm⟩⟩
  · rcases h with ⟨_, hmem⟩ | ⟨hnk, _⟩
    · exact ⟨halfIntToSite k, hmem, halfIntToSite.symm_apply_apply k⟩
    · exact absurd hk hnk

/-- Membership characterization for the negative hole finset `mayaHoleFinset S`. -/
@[grind =] theorem mem_mayaHoleFinset_iff (S : LaurentSeries.MayaState) (k : HalfInt) :
    k ∈ mayaHoleFinset S ↔ ¬k.isPos ∧ mayaMem S k = false := by
  simp only [mayaHoleFinset, Finset.mem_map, Function.Embedding.coeFn_mk, mayaMem_eq_false_iff]
  refine ⟨fun ⟨m, hm, hmk⟩ ↦ ?_, fun ⟨hnk, h⟩ ↦ ?_⟩
  · subst hmk
    have hnk : ¬(halfIntToSite.symm m).isPos := by
      rw [halfIntToSite_symm_isPos_iff]; have := S.holes_nonneg m hm; omega
    exact ⟨hnk, Or.inr ⟨hnk, by simpa using hm⟩⟩
  · rcases h with ⟨hk, _⟩ | ⟨_, hmem⟩
    · exact absurd hk hnk
    · exact ⟨halfIntToSite k, hmem, halfIntToSite.symm_apply_apply k⟩

/-- Charge formula `S.charge = |S⁺| - |S⁻|` via finite half-integer particle/hole sets. -/
theorem mayaState_charge_eq_card_pos_sub_hole (S : LaurentSeries.MayaState) :
    S.charge = ((mayaPosFinset S).card : ℤ) - ((mayaHoleFinset S).card : ℤ) := by
  rw [LaurentSeries.MayaState.charge_def, mayaPosFinset, mayaHoleFinset,
    Finset.card_map, Finset.card_map]

/-- Charge-$n$ sector $\Lambda_n(\mathbb{Z}')$ of Maya states with fermionic charge `n`. -/
abbrev MayaChargeSector (n : ℤ) : Type := {S : LaurentSeries.MayaState // S.charge = n}

/-- Partition of all Maya states into disjoint charge sectors `⊔ n, MayaChargeSector n`. -/
def mayaChargeDecompEquiv : LaurentSeries.MayaState ≃ Σ n : ℤ, MayaChargeSector n where
  toFun S := ⟨S.charge, ⟨S, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨_, ⟨_, rfl⟩⟩; rfl

/-- Countability of `LaurentSeries.MayaState` via `(S.neg, S.holes) : Finset ℤ × Finset ℤ`. -/
scoped instance instCountableMayaState : Countable LaurentSeries.MayaState :=
  Function.Injective.countable (f := fun S : LaurentSeries.MayaState ↦ (S.neg, S.holes))
    fun _ _ h ↦ LaurentSeries.MayaState.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Charge-$n$ vacuum Maya state $v_n = \{n - 1/2, n - 3/2, \dots\} \in \Lambda_n(\mathbb{Z}')$. -/
def chargeVacuum (n : ℤ) : LaurentSeries.MayaState where
  neg := (Finset.Ico 0 n).image (fun m : ℤ ↦ -m - 1)
  holes := (Finset.Ico n 0).image (fun m : ℤ ↦ -m - 1)
  neg_lt _ hx := by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Ico] at hm; omega
  holes_nonneg _ hx := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Ico] at hm; omega

lemma chargeVacuum_neg (n : ℤ) :
    (chargeVacuum n).neg = (Finset.Ico 0 n).image (fun m : ℤ ↦ -m - 1) := by rfl
lemma chargeVacuum_holes (n : ℤ) :
    (chargeVacuum n).holes = (Finset.Ico n 0).image (fun m : ℤ ↦ -m - 1) := by rfl

/-- Half-integer occupation indicator of `chargeVacuum n`. -/
@[simp, grind =] theorem mayaMem_chargeVacuum (n : ℤ) (k : HalfInt) :
    mayaMem (chargeVacuum n) k = decide (k.toInt < n) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mayaMem_iff, chargeVacuum_neg, chargeVacuum_holes]
  simp only [Finset.mem_image, Finset.mem_Ico, halfIntToSite_apply, HalfInt.isPos_iff]
  refine ⟨?_, fun hkn ↦ ?_⟩
  · rintro (⟨_, m, ⟨_, hmn⟩, hmk⟩ | ⟨_, hnh⟩)
    · omega
    · by_contra hge; exact hnh ⟨k.toInt, ⟨not_lt.mp hge, by omega⟩, rfl⟩
  · by_cases hk : 0 ≤ k.toInt
    · exact Or.inl ⟨hk, k.toInt, ⟨hk, hkn⟩, rfl⟩
    · exact Or.inr ⟨hk, fun ⟨m, ⟨hnm, hm0⟩, hmk⟩ ↦ by omega⟩

/-- Site occupation indicator of `chargeVacuum n` at `m : ℤ`. -/
@[simp, grind =] theorem occ_chargeVacuum (n m : ℤ) :
    (chargeVacuum n).occ m = decide (-n ≤ m) := by
  have h := mayaMem_chargeVacuum n (halfIntToSite.symm m)
  rw [mayaMem_def, Equiv.apply_symm_apply, halfIntToSite_symm_apply] at h
  rw [h, decide_eq_decide]; dsimp; omega

/-- The charge of `chargeVacuum n` is `n`. -/
@[simp, grind =] theorem chargeVacuum_charge (n : ℤ) : (chargeVacuum n).charge = n := by
  rw [LaurentSeries.MayaState.charge_def, chargeVacuum_neg, chargeVacuum_holes]
  have hinj : Function.Injective (fun m : ℤ ↦ (-m - 1 : ℤ)) := fun a b h ↦ by dsimp at h; omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
    Int.card_Ico, Int.card_Ico]; omega

/-- The charge-`0` vacuum `chargeVacuum 0` coincides with `LaurentSeries.MayaState.vacuum`. -/
@[simp, grind =] theorem chargeVacuum_zero : chargeVacuum 0 = LaurentSeries.MayaState.vacuum :=
  LaurentSeries.MayaState.ext_occ fun m ↦ by
    simp [occ_chargeVacuum, LaurentSeries.MayaState.vacuum_occ]

/-- The empty Young diagram `⊥` maps to `chargeVacuum 0` under `mayaOfYoungDiagram`. -/
theorem mayaOfYoungDiagram_bot_eq_chargeVacuum :
    LaurentSeries.mayaOfYoungDiagram ⊥ = chargeVacuum 0 := by
  rw [LaurentSeries.mayaOfYoungDiagram_bot, chargeVacuum_zero]

/-- Semi-infinite wedge Hilbert space $\Lambda^{\frac{\infty}{2}}(\mathbb{Z}') =
\ell^2(\Lambda(\mathbb{Z}'), \mathbb{C})$. -/
abbrev WedgeHilbert : Type := lp (fun _ : LaurentSeries.MayaState ↦ ℂ) 2

/-- Orthonormal basis vector $v_S$ in `WedgeHilbert` associated to a Maya state `S`. -/
noncomputable def wedgeBasis (S : LaurentSeries.MayaState) : WedgeHilbert := lp.single 2 S (1 : ℂ)
lemma wedgeBasis_def (S : LaurentSeries.MayaState) : wedgeBasis S = lp.single 2 S 1 := by rfl

@[simp, grind =] lemma wedgeBasis_apply (S S' : LaurentSeries.MayaState) :
    wedgeBasis S S' = if S' = S then (1 : ℂ) else 0 := by
  rw [wedgeBasis_def, lp.single_apply, Pi.single_apply]

@[simp] lemma inner_wedgeBasis_left (S : LaurentSeries.MayaState) (u : WedgeHilbert) :
    ⟪wedgeBasis S, u⟫_ℂ = u S := by
  rw [wedgeBasis_def, lp.inner_single_left, RCLike.inner_apply, starRingEnd_apply]
  change u S * star (1 : ℂ) = u S; rw [star_one, mul_one]

@[simp] lemma inner_wedgeBasis_right (u : WedgeHilbert) (S : LaurentSeries.MayaState) :
    ⟪u, wedgeBasis S⟫_ℂ = star (u S) := by
  rw [wedgeBasis_def, lp.inner_single_right, RCLike.inner_apply, starRingEnd_apply, one_mul]

/-- Orthonormal basis of `WedgeHilbert` as a `HilbertBasis`. -/
noncomputable def wedgeHilbertBasis : HilbertBasis LaurentSeries.MayaState ℂ WedgeHilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ WedgeHilbert)

@[simp] lemma wedgeHilbertBasis_apply (S : LaurentSeries.MayaState) :
    wedgeHilbertBasis S = wedgeBasis S := (wedgeHilbertBasis.repr_symm_single S).symm

/-- Charge-$n$ vacuum vector $v_n$ in `WedgeHilbert`. -/
noncomputable def vacuumVec (n : ℤ) : WedgeHilbert := wedgeBasis (chargeVacuum n)
lemma vacuumVec_def (n : ℤ) : vacuumVec n = wedgeBasis (chargeVacuum n) := by rfl

/-- Young-diagram basis vector $v_\lambda = v_{\mathfrak{S}_0(\lambda)}$ in `WedgeHilbert`. -/
noncomputable def youngVec (μ : YoungDiagram) : WedgeHilbert :=
  wedgeBasis (LaurentSeries.mayaOfYoungDiagram μ)
lemma youngVec_def (μ : YoungDiagram) :
    youngVec μ = wedgeBasis (LaurentSeries.mayaOfYoungDiagram μ) := by rfl

/-- The Young-diagram basis vector of `⊥` is `vacuumVec 0`. -/
@[simp, grind =] theorem youngVec_bot : youngVec ⊥ = vacuumVec 0 := by
  rw [youngVec_def, vacuumVec_def, mayaOfYoungDiagram_bot_eq_chargeVacuum]

/-- Canonical $\mathbb{C}$-linear embedding `FermionFock ℂ →ₗ[ℂ] WedgeHilbert`. -/
noncomputable def fockToHilbert : LaurentSeries.FermionFock ℂ →ₗ[ℂ] WedgeHilbert :=
  Finsupp.linearCombination ℂ wedgeBasis
lemma fockToHilbert_def : fockToHilbert = Finsupp.linearCombination ℂ wedgeBasis := by rfl

/-- Action of `fockToHilbert` on a single `Finsupp` basis term. -/
@[simp, grind =] theorem fockToHilbert_single (S : LaurentSeries.MayaState) (c : ℂ) :
    fockToHilbert (Finsupp.single S c) = c • wedgeBasis S := by
  rw [fockToHilbert_def, Finsupp.linearCombination_single]

/-- `fockToHilbert` sends `fermBasis ℂ S` to `wedgeBasis S`. -/
@[simp, grind =] theorem fockToHilbert_fermBasis (S : LaurentSeries.MayaState) :
    fockToHilbert (LaurentSeries.fermBasis ℂ S) = wedgeBasis S := by
  rw [LaurentSeries.fermBasis_def, fockToHilbert_single, one_smul]

/-- `fockToHilbert` sends the algebraic vacuum `fermVacuum ℂ` to `vacuumVec 0`. -/
@[simp, grind =] theorem fockToHilbert_fermVacuum :
    fockToHilbert (LaurentSeries.fermVacuum ℂ) = vacuumVec 0 := by
  rw [LaurentSeries.fermVacuum_def, fockToHilbert_single, one_smul, vacuumVec_def,
    chargeVacuum_zero]

/-- Coordinate evaluation of `fockToHilbert x` at a Maya state `S` equals `x S`. -/
theorem fockToHilbert_apply_eval (x : LaurentSeries.FermionFock ℂ) (S : LaurentSeries.MayaState) :
    fockToHilbert x S = x S := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, lp.coeFn_add, Pi.add_apply, hf, hg, Finsupp.coe_add, Pi.add_apply]
  | single S₀ c =>
    rw [fockToHilbert_single, lp.coeFn_smul, Pi.smul_apply, wedgeBasis_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases h : S = S₀ <;> simp [h, eq_comm]

/-- Injectivity of the canonical embedding `fockToHilbert`. -/
theorem fockToHilbert_injective : Function.Injective fockToHilbert := fun x y hxy ↦
  Finsupp.ext fun S ↦ by
    simpa only [fockToHilbert_apply_eval] using congrArg (fun u : WedgeHilbert ↦ u S) hxy

/-- Symmetric $\mathbb{C}$-bilinear pairing $\langle\!\langle u, v \rangle\!\rangle =
\sum_{S \in \Lambda(\mathbb{Z}')} u(S) v(S)$ on `WedgeHilbert`. -/
noncomputable def fockPairing (u v : WedgeHilbert) : ℂ :=
  ∑' S : LaurentSeries.MayaState, u S * v S
lemma fockPairing_def (u v : WedgeHilbert) :
    fockPairing u v = ∑' S : LaurentSeries.MayaState, u S * v S := by rfl

/-- Absolute summability of the coordinatewise product `u S * v S` for `u, v : WedgeHilbert`. -/
theorem summable_norm_mul_of_wedgeHilbert (u v : WedgeHilbert) :
    Summable (fun S : LaurentSeries.MayaState ↦ ‖u S * v S‖) := by
  have h2 : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa using Real.HolderConjugate.two_two
  simpa only [norm_mul] using lp.summable_mul h2 u v

/-- Cauchy--Schwarz bound `‖fockPairing u v‖ ≤ ‖u‖ * ‖v‖` on `WedgeHilbert`. -/
theorem norm_fockPairing_le (u v : WedgeHilbert) : ‖fockPairing u v‖ ≤ ‖u‖ * ‖v‖ := by
  have h2 : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa using Real.HolderConjugate.two_two
  rw [fockPairing_def]
  exact (norm_tsum_le_tsum_norm (summable_norm_mul_of_wedgeHilbert u v)).trans
    (by simpa only [norm_mul] using lp.tsum_mul_le_mul_norm' h2 u v)

/-- Symmetry `fockPairing u v = fockPairing v u` of the $\mathbb{C}$-bilinear pairing. -/
theorem fockPairing_comm (u v : WedgeHilbert) : fockPairing u v = fockPairing v u :=
  tsum_congr fun _ ↦ mul_comm _ _

/-- Pairing `u` on the right with `wedgeBasis S` extracts the coordinate `u S`. -/
@[simp, grind =] theorem fockPairing_wedgeBasis_right (u : WedgeHilbert)
    (S : LaurentSeries.MayaState) : fockPairing u (wedgeBasis S) = u S := by
  rw [fockPairing_def, tsum_eq_single S] <;> [simp; exact fun S' hS' ↦ by simp [hS']]

/-- Pairing `wedgeBasis S` on the left with `u` extracts the coordinate `u S`. -/
@[simp, grind =] theorem fockPairing_wedgeBasis_left (S : LaurentSeries.MayaState)
    (u : WedgeHilbert) : fockPairing (wedgeBasis S) u = u S := by
  rw [fockPairing_comm, fockPairing_wedgeBasis_right]

/-- Pairing with `vacuumVec n` coincides with the inner product `⟪vacuumVec n, u⟫_ℂ`. -/
theorem fockPairing_vacuumVec (u : WedgeHilbert) (n : ℤ) :
    fockPairing u (vacuumVec n) = ⟪vacuumVec n, u⟫_ℂ := by
  rw [vacuumVec_def, fockPairing_wedgeBasis_right, inner_wedgeBasis_left]

/-! ### 2. Fermionic operators $\psi_k, \psi_k^*$ and CAR -/

/-- Algebraic creation operator $\psi_k$ on `LaurentSeries.FermionFock ℂ` at `k : HalfInt`. -/
noncomputable def psiEnd (k : HalfInt) : Module.End ℂ (LaurentSeries.FermionFock ℂ) :=
  LaurentSeries.fermCreate ℂ (halfIntToSite k)
lemma psiEnd_def (k : HalfInt) : psiEnd k = LaurentSeries.fermCreate ℂ (halfIntToSite k) := by rfl

/-- Algebraic annihilation operator $\psi_k^*$ on `FermionFock ℂ` at `k : HalfInt`. -/
noncomputable def psiStarEnd (k : HalfInt) : Module.End ℂ (LaurentSeries.FermionFock ℂ) :=
  LaurentSeries.fermAnnih ℂ (halfIntToSite k)
lemma psiStarEnd_def (k : HalfInt) :
    psiStarEnd k = LaurentSeries.fermAnnih ℂ (halfIntToSite k) := by rfl

/-- Action of `psiEnd k` on a single `Finsupp` basis term. -/
@[simp, grind =] theorem psiEnd_single (k : HalfInt) (S : LaurentSeries.MayaState) (c : ℂ) :
    psiEnd k (Finsupp.single S c) = if mayaMem S k = false then
      ((-1 : ℂ) ^ S.countLt (halfIntToSite k)) • Finsupp.single (S.insertSite (halfIntToSite k)) c
      else 0 := by rw [psiEnd_def, LaurentSeries.fermCreate_single, mayaMem_def]

/-- Action of `psiStarEnd k` on a single `Finsupp` basis term. -/
@[simp, grind =] theorem psiStarEnd_single (k : HalfInt) (S : LaurentSeries.MayaState) (c : ℂ) :
    psiStarEnd k (Finsupp.single S c) = if mayaMem S k = true then
      ((-1 : ℂ) ^ S.countLt (halfIntToSite k)) • Finsupp.single (S.eraseSite (halfIntToSite k)) c
      else 0 := by rw [psiStarEnd_def, LaurentSeries.fermAnnih_single, mayaMem_def]

private def insertSiteEquiv (m : ℤ) :
    {S : LaurentSeries.MayaState // S.occ m = false} ≃
      {S : LaurentSeries.MayaState // S.occ m = true} where
  toFun S := ⟨S.1.insertSite m, S.1.occ_insertSite_self m⟩
  invFun S := ⟨S.1.eraseSite m, S.1.occ_eraseSite_self m⟩
  left_inv S := Subtype.ext (S.1.eraseSite_insertSite_of_occ_eq_false S.2)
  right_inv S := Subtype.ext (S.1.insertSite_eraseSite_of_occ S.2)

/-- Membership and norm bound in $\ell^2$ for a coordinate-shift operator supported on `p` with
injective preimage map `g` and unit-modulus phase `sgn`. -/
theorem memℓp_shiftStep (u : WedgeHilbert) (p : LaurentSeries.MayaState → Prop)
    [DecidablePred p] (g : LaurentSeries.MayaState → LaurentSeries.MayaState)
    (sgn : LaurentSeries.MayaState → ℂ) (hsgn : ∀ S, ‖sgn S‖ = 1)
    (hginj : ∀ a b, p a → p b → g a = g b → a = b) :
    let f : LaurentSeries.MayaState → ℂ := fun S ↦ if p S then sgn S * u (g S) else 0
    Memℓp f 2 ∧ ∀ hf : Memℓp f 2, ‖(⟨f, hf⟩ : WedgeHilbert)‖ ≤ 1 * ‖u‖ := by
  intro f
  have hmem_u : Summable (fun S : LaurentSeries.MayaState ↦ ‖u S‖ ^ (2 : ℝ)) :=
    (lp.memℓp u).summable (by norm_num)
  have hfin (s : Finset LaurentSeries.MayaState) :
      ∑ S ∈ s, ‖f S‖ ^ (2 : ℝ) ≤ ‖u‖ ^ (2 : ℝ) := by
    have hnorm_u := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    simp only [ENNReal.toReal_ofNat] at hnorm_u
    rw [hnorm_u]
    have hs1 : ∑ S ∈ s, ‖f S‖ ^ (2 : ℝ) = ∑ S ∈ s.filter p, ‖u (g S)‖ ^ (2 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not s p]
      have hz : ∑ S ∈ s.filter (fun S ↦ ¬p S), ‖f S‖ ^ (2 : ℝ) = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by simp [f, (Finset.mem_filter.mp hS).2]
      rw [hz, add_zero]
      exact Finset.sum_congr rfl fun S hS ↦ by simp [f, (Finset.mem_filter.mp hS).2, hsgn S]
    have hs2 : ∑ S ∈ s.filter p, ‖u (g S)‖ ^ (2 : ℝ) =
        ∑ S' ∈ (s.filter p).image g, ‖u S'‖ ^ (2 : ℝ) :=
      (Finset.sum_image (f := fun S' ↦ ‖u S'‖ ^ (2 : ℝ)) fun a ha b hb hab ↦
        hginj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab).symm
    rw [hs1, hs2]
    exact hmem_u.sum_le_tsum _ fun _ _ ↦ by positivity
  refine ⟨(memℓp_gen_iff (by norm_num)).mpr (summable_of_sum_le (fun _ ↦ by positivity) hfin),
    fun hf' ↦ ?_⟩
  rw [one_mul]; refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg u) ?_
  have hsum_f : Summable (fun S : LaurentSeries.MayaState ↦ ‖f S‖ ^ (2 : ℝ)) := by
    simpa using (memℓp_gen_iff (by norm_num)).mp hf'
  simpa [ENNReal.toReal_ofNat] using hsum_f.tsum_le_of_sum_le hfin

/-- Bounded coordinate-shift operator on `WedgeHilbert` supported on `p` with injective preimage
map `g` and unit-modulus phase `sgn`. -/
noncomputable def shiftStepCLM (p : LaurentSeries.MayaState → Prop) [DecidablePred p]
    (g : LaurentSeries.MayaState → LaurentSeries.MayaState)
    (sgn : LaurentSeries.MayaState → ℂ) (hsgn : ∀ S, ‖sgn S‖ = 1)
    (hginj : ∀ a b, p a → p b → g a = g b → a = b) : WedgeHilbert →L[ℂ] WedgeHilbert :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨_, (memℓp_shiftStep u p g sgn hsgn hginj).1⟩
      map_add' := fun u v ↦ by
        ext S'; change (if p S' then sgn S' * (u + v) (g S') else 0) =
          (if p S' then _ else 0) + (if p S' then _ else 0)
        split_ifs <;> simp [mul_add]
      map_smul' := fun c u ↦ by
        ext S'; change (if p S' then sgn S' * (c • u) (g S') else 0) =
          c * (if p S' then _ else 0)
        split_ifs <;> simp [mul_left_comm] }
    1 fun u ↦ (memℓp_shiftStep u p g sgn hsgn hginj).2 _

private lemma shiftStepCLM_norm_le (p : LaurentSeries.MayaState → Prop) [DecidablePred p]
    (g : LaurentSeries.MayaState → LaurentSeries.MayaState)
    (sgn : LaurentSeries.MayaState → ℂ) (hsgn : ∀ S, ‖sgn S‖ = 1)
    (hginj : ∀ a b, p a → p b → g a = g b → a = b) :
    ‖shiftStepCLM p g sgn hsgn hginj‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun u ↦ (memℓp_shiftStep u p g sgn hsgn hginj).2 _

private lemma shiftStepCLM_wedgeBasis {p q : LaurentSeries.MayaState → Prop} [DecidablePred p]
    [DecidablePred q] {g f : LaurentSeries.MayaState → LaurentSeries.MayaState}
    {sgn : LaurentSeries.MayaState → ℂ} {hsgn : ∀ S, ‖sgn S‖ = 1}
    {hginj : ∀ a b, p a → p b → g a = g b → a = b} (S : LaurentSeries.MayaState)
    (hpq : q S → p (f S) ∧ g (f S) = S)
    (hqp : ∀ S', p S' → g S' = S → q S ∧ f S = S') :
    shiftStepCLM p g sgn hsgn hginj (wedgeBasis S) =
      if q S then sgn (f S) • wedgeBasis (f S) else 0 := by
  ext S'
  have hev : shiftStepCLM p g sgn hsgn hginj (wedgeBasis S) S' =
      if p S' then sgn S' * wedgeBasis S (g S') else 0 := by
    simp only [shiftStepCLM, LinearMap.mkContinuous_apply]; rfl
  rw [hev]
  by_cases hq : q S
  · rw [ite_eq_left hq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, wedgeBasis_apply]
    by_cases hS' : S' = f S
    · subst hS'; obtain ⟨hp, hg⟩ := hpq hq
      rw [ite_eq_left hp, hg, wedgeBasis_apply, ite_eq_left rfl, mul_one, ite_eq_left rfl, mul_one]
    · rw [wedgeBasis_apply, ite_eq_right hS', mul_zero]
      by_cases hp : p S'
      · rw [ite_eq_left hp, ite_eq_right (fun hg ↦ hS' (hqp S' hp hg).2.symm), mul_zero]
      · rw [ite_eq_right hp]
  · rw [ite_eq_right hq, lp.coeFn_zero, Pi.zero_apply]
    by_cases hp : p S'
    · rw [ite_eq_left hp, wedgeBasis_apply, ite_eq_right (fun hg ↦ hq (hqp S' hp hg).1), mul_zero]
    · rw [ite_eq_right hp]

/-- Bounded fermionic creation operator $\psi_k$ on `WedgeHilbert` for `k : HalfInt`. -/
noncomputable def psiCLM (k : HalfInt) : WedgeHilbert →L[ℂ] WedgeHilbert :=
  let m := halfIntToSite k
  shiftStepCLM (fun S' ↦ S'.occ m = true) (fun S' ↦ S'.eraseSite m)
    (fun S' ↦ (-1 : ℂ) ^ ((S'.eraseSite m).countLt m)) (fun _ ↦ by simp) fun a b ha hb h ↦ by
      have := congrArg (fun T : LaurentSeries.MayaState ↦ T.insertSite m) h
      rwa [LaurentSeries.MayaState.insertSite_eraseSite_of_occ a ha,
        LaurentSeries.MayaState.insertSite_eraseSite_of_occ b hb] at this

/-- Bounded fermionic annihilation operator $\psi_k^*$ on `WedgeHilbert` for `k : HalfInt`. -/
noncomputable def psiStarCLM (k : HalfInt) : WedgeHilbert →L[ℂ] WedgeHilbert :=
  let m := halfIntToSite k
  shiftStepCLM (fun S' ↦ S'.occ m = false) (fun S' ↦ S'.insertSite m)
    (fun S' ↦ (-1 : ℂ) ^ ((S'.insertSite m).countLt m)) (fun _ ↦ by simp) fun a b ha hb h ↦ by
      have := congrArg (fun T : LaurentSeries.MayaState ↦ T.eraseSite m) h
      rwa [LaurentSeries.MayaState.eraseSite_insertSite_of_occ_eq_false a ha,
        LaurentSeries.MayaState.eraseSite_insertSite_of_occ_eq_false b hb] at this

lemma psiCLM_apply_eval (k : HalfInt) (u : WedgeHilbert) (S' : LaurentSeries.MayaState) :
    psiCLM k u S' = if mayaMem S' k = true then
      (-1 : ℂ) ^ ((S'.eraseSite (halfIntToSite k)).countLt (halfIntToSite k)) *
        u (S'.eraseSite (halfIntToSite k)) else 0 := by
  rw [mayaMem_def]; simp only [psiCLM, shiftStepCLM, LinearMap.mkContinuous_apply]; rfl

lemma psiStarCLM_apply_eval (k : HalfInt) (u : WedgeHilbert) (S' : LaurentSeries.MayaState) :
    psiStarCLM k u S' = if mayaMem S' k = false then
      (-1 : ℂ) ^ ((S'.insertSite (halfIntToSite k)).countLt (halfIntToSite k)) *
        u (S'.insertSite (halfIntToSite k)) else 0 := by
  rw [mayaMem_def]; simp only [psiStarCLM, shiftStepCLM, LinearMap.mkContinuous_apply]; rfl

/-- Operator norm bound `‖psiCLM k‖ ≤ 1` for the fermionic creation operator. -/
theorem norm_psiCLM_le (k : HalfInt) : ‖psiCLM k‖ ≤ 1 := by
  rw [psiCLM]; exact shiftStepCLM_norm_le _ _ _ _ _

/-- Operator norm bound `‖psiStarCLM k‖ ≤ 1` for the fermionic annihilation operator. -/
theorem norm_psiStarCLM_le (k : HalfInt) : ‖psiStarCLM k‖ ≤ 1 := by
  rw [psiStarCLM]; exact shiftStepCLM_norm_le _ _ _ _ _

/-- Action of `psiCLM k` on an orthonormal basis vector `wedgeBasis S`. -/
@[simp, grind =] theorem psiCLM_wedgeBasis (k : HalfInt) (S : LaurentSeries.MayaState) :
    psiCLM k (wedgeBasis S) = if mayaMem S k = false then
      ((-1 : ℂ) ^ S.countLt (halfIntToSite k)) • wedgeBasis (S.insertSite (halfIntToSite k))
      else 0 := by
  let m := halfIntToSite k
  rw [psiCLM, shiftStepCLM_wedgeBasis (q := fun T ↦ T.occ m = false)
    (f := fun T ↦ T.insertSite m) S
    (fun h ↦ ⟨S.occ_insertSite_self m, S.eraseSite_insertSite_of_occ_eq_false h⟩)
    (fun S' hp hg ↦ by
      have hins : (S'.eraseSite m).insertSite m = S.insertSite m :=
        congrArg (fun T : LaurentSeries.MayaState ↦ T.insertSite m) hg
      rw [S'.insertSite_eraseSite_of_occ hp] at hins
      exact ⟨by rw [← hg, S'.occ_eraseSite_self], hins.symm⟩), mayaMem_def]
  split_ifs with h
  · rw [S.eraseSite_insertSite_of_occ_eq_false h]
  · rfl

/-- Action of `psiStarCLM k` on an orthonormal basis vector `wedgeBasis S`. -/
@[simp, grind =] theorem psiStarCLM_wedgeBasis (k : HalfInt) (S : LaurentSeries.MayaState) :
    psiStarCLM k (wedgeBasis S) = if mayaMem S k = true then
      ((-1 : ℂ) ^ S.countLt (halfIntToSite k)) • wedgeBasis (S.eraseSite (halfIntToSite k))
      else 0 := by
  let m := halfIntToSite k
  rw [psiStarCLM, shiftStepCLM_wedgeBasis (q := fun T ↦ T.occ m = true)
    (f := fun T ↦ T.eraseSite m) S
    (fun h ↦ ⟨S.occ_eraseSite_self m, S.insertSite_eraseSite_of_occ h⟩)
    (fun S' hp hg ↦ by
      have her : (S'.insertSite m).eraseSite m = S.eraseSite m :=
        congrArg (fun T : LaurentSeries.MayaState ↦ T.eraseSite m) hg
      rw [S'.eraseSite_insertSite_of_occ_eq_false hp] at her
      exact ⟨by rw [← hg, S'.occ_insertSite_self], her.symm⟩), mayaMem_def]
  split_ifs with h
  · rw [S.insertSite_eraseSite_of_occ h]
  · rfl

/-- Intertwining between the algebraic creation operator `psiEnd k` and `psiCLM k`. -/
@[simp, grind =] theorem fockToHilbert_psiEnd (k : HalfInt) (x : LaurentSeries.FermionFock ℂ) :
    fockToHilbert (psiEnd k x) = psiCLM k (fockToHilbert x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, map_add, map_add, hg]
  | single S c =>
    rw [psiEnd_single, fockToHilbert_single, map_smul, psiCLM_wedgeBasis]
    split_ifs <;> simp [smul_smul, mul_comm]

/-- Intertwining between `psiStarEnd k` and `psiStarCLM k`. -/
@[simp, grind =] theorem fockToHilbert_psiStarEnd (k : HalfInt)
    (x : LaurentSeries.FermionFock ℂ) :
    fockToHilbert (psiStarEnd k x) = psiStarCLM k (fockToHilbert x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, map_add, map_add, hg]
  | single S c =>
    rw [psiStarEnd_single, fockToHilbert_single, map_smul, psiStarCLM_wedgeBasis]
    split_ifs <;> simp [smul_smul, mul_comm]

private lemma wedge_clm_ext {T₁ T₂ : WedgeHilbert →L[ℂ] WedgeHilbert}
    (h : ∀ S : LaurentSeries.MayaState, T₁ (wedgeBasis S) = T₂ (wedgeBasis S)) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun u ↦ ((wedgeHilbertBasis.hasSum_repr u).mapL T₁).unique
    (((wedgeHilbertBasis.hasSum_repr u).mapL T₂).congr_fun fun S ↦ by simp [h S])

private lemma tsum_subtype_of_compl_zero {α : Type*} (s : Set α) (f : α → ℂ)
    (hz : ∀ a ∉ s, f a = 0) : (∑' a : α, f a) = ∑' a : s, f a.1 :=
  (tsum_subtype_eq_of_support_subset fun a ha ↦ by by_contra hna; exact ha (hz a hna)).symm

private lemma tsum_psiStar_mul_eq_tsum_mul_psi (k : HalfInt) (u v : WedgeHilbert) :
    (∑' S : LaurentSeries.MayaState, psiStarCLM k u S * v S) =
      ∑' S' : LaurentSeries.MayaState, u S' * psiCLM k v S' := by
  let m := halfIntToSite k
  let f : LaurentSeries.MayaState → ℂ := fun S ↦ psiStarCLM k u S * v S
  let g : LaurentSeries.MayaState → ℂ := fun S' ↦ u S' * psiCLM k v S'
  have hf0 : ∀ S ∉ {S : LaurentSeries.MayaState | S.occ m = false}, f S = 0 := fun S h ↦ by
    have hocc : ¬mayaMem S k = false := by rwa [mayaMem_def]
    change psiStarCLM k u S * v S = 0; rw [psiStarCLM_apply_eval, ite_eq_right hocc, zero_mul]
  have hg0 : ∀ S' ∉ {S' : LaurentSeries.MayaState | S'.occ m = true}, g S' = 0 := fun S' h ↦ by
    have hocc : ¬mayaMem S' k = true := by rwa [mayaMem_def]
    change u S' * psiCLM k v S' = 0; rw [psiCLM_apply_eval, ite_eq_right hocc, mul_zero]
  have hbij : (∑' S : {S : LaurentSeries.MayaState // S.occ m = false}, f S.1) =
      ∑' S' : {S' : LaurentSeries.MayaState // S'.occ m = true}, g S'.1 := by
    rw [← (insertSiteEquiv m).tsum_eq (fun S' ↦ g S'.1)]
    refine tsum_congr fun S ↦ ?_; dsimp [f, g, insertSiteEquiv]
    have h1 : mayaMem S.1 k = false := mayaMem_def S.1 k ▸ S.2
    have h2 : mayaMem (S.1.insertSite m) k = true :=
      mayaMem_def (S.1.insertSite m) k ▸ S.1.occ_insertSite_self m
    rw [psiStarCLM_apply_eval, psiCLM_apply_eval, ite_eq_left h1, ite_eq_left h2]
    have hme : halfIntToSite k = m := rfl
    rw [hme, S.1.eraseSite_insertSite_of_occ_eq_false S.2, S.1.countLt_insertSite_of_le le_rfl]
    ring
  change ∑' S, f S = ∑' S', g S'
  rw [tsum_subtype_of_compl_zero _ f hf0, tsum_subtype_of_compl_zero _ g hg0]; exact hbij

/-- Adjoint identity $(\psi_k)^* = \psi_k^*$ on `WedgeHilbert`. -/
@[simp, grind =] theorem psiCLM_adjoint (k : HalfInt) : (psiCLM k).adjoint = psiStarCLM k := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  let m := halfIntToSite k
  let f : LaurentSeries.MayaState → ℂ := fun S ↦ inner ℂ (psiStarCLM k x S) (y S)
  let g : LaurentSeries.MayaState → ℂ := fun S' ↦ inner ℂ (x S') (psiCLM k y S')
  have hf0 : ∀ S ∉ {S : LaurentSeries.MayaState | S.occ m = false}, f S = 0 := fun S h ↦ by
    have hocc : ¬mayaMem S k = false := by rwa [mayaMem_def]
    change inner ℂ (psiStarCLM k x S) (y S) = 0
    rw [psiStarCLM_apply_eval, ite_eq_right hocc, inner_zero_left]
  have hg0 : ∀ S' ∉ {S' : LaurentSeries.MayaState | S'.occ m = true}, g S' = 0 := fun S' h ↦ by
    have hocc : ¬mayaMem S' k = true := by rwa [mayaMem_def]
    change inner ℂ (x S') (psiCLM k y S') = 0
    rw [psiCLM_apply_eval, ite_eq_right hocc, inner_zero_right]
  have hbij : (∑' S : {S : LaurentSeries.MayaState // S.occ m = false}, f S.1) =
      ∑' S' : {S' : LaurentSeries.MayaState // S'.occ m = true}, g S'.1 := by
    rw [← (insertSiteEquiv m).tsum_eq (fun S' ↦ g S'.1)]
    refine tsum_congr fun S ↦ ?_; dsimp [f, g, insertSiteEquiv]
    have h1 : mayaMem S.1 k = false := mayaMem_def S.1 k ▸ S.2
    have h2 : mayaMem (S.1.insertSite m) k = true :=
      mayaMem_def (S.1.insertSite m) k ▸ S.1.occ_insertSite_self m
    rw [psiStarCLM_apply_eval, psiCLM_apply_eval, ite_eq_left h1, ite_eq_left h2]
    have hme : halfIntToSite k = m := rfl
    rw [hme, S.1.eraseSite_insertSite_of_occ_eq_false S.2, S.1.countLt_insertSite_of_le le_rfl]
    simp only [starRingEnd_apply, star_mul, star_pow, star_neg, star_one]; ring
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  change ∑' S, f S = ∑' S', g S'
  rw [tsum_subtype_of_compl_zero _ f hf0, tsum_subtype_of_compl_zero _ g hg0]; exact hbij

/-- Adjoint identity $(\psi_k^*)^* = \psi_k$ on `WedgeHilbert`. -/
@[simp, grind =] theorem psiStarCLM_adjoint (k : HalfInt) :
    (psiStarCLM k).adjoint = psiCLM k := by
  rw [← psiCLM_adjoint k, ContinuousLinearMap.adjoint_adjoint]

/-- Transpose symmetry for the $\mathbb{C}$-bilinear pairing:
`fockPairing (psiCLM k u) v = fockPairing u (psiStarCLM k v)`. -/
theorem fockPairing_psiCLM_left (k : HalfInt) (u v : WedgeHilbert) :
    fockPairing (psiCLM k u) v = fockPairing u (psiStarCLM k v) := by
  rw [fockPairing_comm (psiCLM k u) v, fockPairing_def, fockPairing_def,
    ← tsum_psiStar_mul_eq_tsum_mul_psi]
  exact tsum_congr fun _ ↦ mul_comm _ _

/-- Occupation projection $\psi_k \psi_k^* v_S = \mathbf{1}_{k \in S} v_S$. -/
theorem psiCLM_comp_psiStarCLM_wedgeBasis (k : HalfInt)
    (S : LaurentSeries.MayaState) :
    (psiCLM k ∘L psiStarCLM k) (wedgeBasis S) = if mayaMem S k then wedgeBasis S else 0 := by
  rw [ContinuousLinearMap.comp_apply, psiStarCLM_wedgeBasis]
  by_cases h : mayaMem S k = true
  · rw [ite_eq_left h, ite_eq_left h, map_smul, psiCLM_wedgeBasis, mayaMem_def,
      LaurentSeries.MayaState.occ_eraseSite_self, ite_eq_left rfl,
      LaurentSeries.MayaState.countLt_eraseSite_of_le _ le_rfl,
      LaurentSeries.MayaState.insertSite_eraseSite_of_occ _ (mayaMem_def S k ▸ h), smul_smul,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

/-- Hole projection $\psi_k^* \psi_k v_S = \mathbf{1}_{k \notin S} v_S$. -/
theorem psiStarCLM_comp_psiCLM_wedgeBasis (k : HalfInt)
    (S : LaurentSeries.MayaState) :
    (psiStarCLM k ∘L psiCLM k) (wedgeBasis S) = if mayaMem S k then 0 else wedgeBasis S := by
  rw [ContinuousLinearMap.comp_apply, psiCLM_wedgeBasis]
  by_cases h : mayaMem S k = false
  · have hnt : ¬ mayaMem S k = true := by simp [h]
    rw [ite_eq_left h, ite_eq_right hnt, map_smul, psiStarCLM_wedgeBasis, mayaMem_def,
      LaurentSeries.MayaState.occ_insertSite_self, ite_eq_left rfl,
      LaurentSeries.MayaState.countLt_insertSite_of_le _ le_rfl,
      LaurentSeries.MayaState.eraseSite_insertSite_of_occ_eq_false _ (mayaMem_def S k ▸ h),
      smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  · have ht : mayaMem S k = true := Bool.eq_true_of_not_eq_false h
    rw [ite_eq_right h, ite_eq_left ht, map_zero]

/-- Algebraic CAR: $\psi_k \psi_l^* + \psi_l^* \psi_k = \delta_{k,l} \cdot 1$. -/
theorem psiEnd_mul_psiStarEnd_add (k l : HalfInt) :
    psiEnd k * psiStarEnd l + psiStarEnd l * psiEnd k = if k = l then 1 else 0 := by
  rw [psiEnd_def, psiStarEnd_def, LaurentSeries.fermCreate_mul_fermAnnih_add]
  simp only [halfIntToSite.injective.eq_iff]

/-- Algebraic CAR: $\psi_k \psi_l + \psi_l \psi_k = 0$ on `FermionFock ℂ`. -/
theorem psiEnd_mul_psiEnd_add (k l : HalfInt) : psiEnd k * psiEnd l + psiEnd l * psiEnd k = 0 := by
  rw [psiEnd_def, psiEnd_def, LaurentSeries.fermCreate_mul_fermCreate_add]

/-- Algebraic CAR: $\psi_k^* \psi_l^* + \psi_l^* \psi_k^* = 0$ on `FermionFock ℂ`. -/
theorem psiStarEnd_mul_psiStarEnd_add (k l : HalfInt) :
    psiStarEnd k * psiStarEnd l + psiStarEnd l * psiStarEnd k = 0 := by
  rw [psiStarEnd_def, psiStarEnd_def, LaurentSeries.fermAnnih_mul_fermAnnih_add]

/-- Hilbert-space CAR: $\psi_k \psi_l^* + \psi_l^* \psi_k = \delta_{k,l} \cdot 1$. -/
theorem psiCLM_comp_psiStarCLM_add (k l : HalfInt) :
    psiCLM k ∘L psiStarCLM l + psiStarCLM l ∘L psiCLM k = if k = l then 1 else 0 := by
  refine wedge_clm_ext fun S ↦ ?_
  have h := congrArg (fun x ↦ fockToHilbert (x (LaurentSeries.fermBasis ℂ S)))
    (psiEnd_mul_psiStarEnd_add k l)
  simp only [LinearMap.add_apply, map_add, mul_apply_eq_comp, fockToHilbert_psiEnd,
    fockToHilbert_psiStarEnd, fockToHilbert_fermBasis] at h
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]
  split_ifs <;> simp

/-- Hilbert-space CAR: $\psi_k \psi_l + \psi_l \psi_k = 0$. -/
theorem psiCLM_comp_psiCLM_add (k l : HalfInt) :
    psiCLM k ∘L psiCLM l + psiCLM l ∘L psiCLM k = 0 := by
  refine wedge_clm_ext fun S ↦ ?_
  have h := congrArg (fun x ↦ fockToHilbert (x (LaurentSeries.fermBasis ℂ S)))
    (psiEnd_mul_psiEnd_add k l)
  simpa only [LinearMap.add_apply, LinearMap.zero_apply, map_add, map_zero, mul_apply_eq_comp,
    fockToHilbert_psiEnd, fockToHilbert_fermBasis, add_apply, ContinuousLinearMap.comp_apply,
    zero_apply] using h

/-- Hilbert-space CAR: $\psi_k^* \psi_l^* + \psi_l^* \psi_k^* = 0$. -/
theorem psiStarCLM_comp_psiStarCLM_add (k l : HalfInt) :
    psiStarCLM k ∘L psiStarCLM l + psiStarCLM l ∘L psiStarCLM k = 0 := by
  refine wedge_clm_ext fun S ↦ ?_
  have h := congrArg (fun x ↦ fockToHilbert (x (LaurentSeries.fermBasis ℂ S)))
    (psiStarEnd_mul_psiStarEnd_add k l)
  simpa only [LinearMap.add_apply, LinearMap.zero_apply, map_add, map_zero, mul_apply_eq_comp,
    fockToHilbert_psiStarEnd, fockToHilbert_fermBasis, add_apply, ContinuousLinearMap.comp_apply,
    zero_apply] using h

/-! ### 3. Charge $C$, shift $R$, and bosonic modes $\alpha_n$ -/

/-- Algebraic charge operator $C$ acting on `LaurentSeries.FermionFock ℂ` by
$C v_S = \mathrm{charge}(S) v_S$. -/
noncomputable def chargeEnd : Module.End ℂ (LaurentSeries.FermionFock ℂ) :=
  Finsupp.linearCombination ℂ fun S : LaurentSeries.MayaState ↦
    (S.charge : ℂ) • LaurentSeries.fermBasis ℂ S

lemma chargeEnd_def : chargeEnd = Finsupp.linearCombination ℂ fun S : LaurentSeries.MayaState ↦
    (S.charge : ℂ) • LaurentSeries.fermBasis ℂ S := by rfl

/-- Action of `chargeEnd` on a single `Finsupp` basis term. -/
@[simp, grind =] theorem chargeEnd_single (S : LaurentSeries.MayaState) (c : ℂ) :
    chargeEnd (Finsupp.single S c) = ((S.charge : ℂ) * c) • Finsupp.single S 1 := by
  rw [chargeEnd_def, Finsupp.linearCombination_single, LaurentSeries.fermBasis_def, smul_smul,
    mul_comm]

/-- Eigenvalue equation `chargeEnd (fermBasis ℂ S) = S.charge • fermBasis ℂ S`. -/
@[simp, grind =] theorem chargeEnd_fermBasis (S : LaurentSeries.MayaState) :
    chargeEnd (LaurentSeries.fermBasis ℂ S) = (S.charge : ℂ) • LaurentSeries.fermBasis ℂ S := by
  rw [LaurentSeries.fermBasis_def, chargeEnd_single, mul_one]

/-- Normal-ordered mode formula $C = \sum_{k > 0} (\psi_k \psi_k^* - \psi_{-k}^* \psi_{-k})$ on
any basis vector `fermBasis ℂ S` and finite positive-half-integer window covering `S.neg` and
`S.holes`. -/
theorem chargeEnd_fermBasis_eq_sum_pos (S : LaurentSeries.MayaState) {N : ℕ}
    (hN : LaurentSeries.mayaBound S ≤ N) :
    chargeEnd (LaurentSeries.fermBasis ℂ S) =
      ∑ m ∈ Finset.range N,
        (psiEnd ⟨m⟩ * psiStarEnd ⟨m⟩ - psiStarEnd (-⟨m⟩) * psiEnd (-⟨m⟩))
          (LaurentSeries.fermBasis ℂ S) := by
  have h1 (m : ℕ) : (psiEnd ⟨m⟩ * psiStarEnd ⟨m⟩) (LaurentSeries.fermBasis ℂ S) =
      if -(m : ℤ) - 1 ∈ S.neg then LaurentSeries.fermBasis ℂ S else 0 := by
    apply fockToHilbert_injective
    have hcomp : fockToHilbert ((psiEnd ⟨m⟩ * psiStarEnd ⟨m⟩) (LaurentSeries.fermBasis ℂ S)) =
        (psiCLM ⟨m⟩ ∘L psiStarCLM ⟨m⟩) (wedgeBasis S) := by
      change fockToHilbert (psiEnd ⟨m⟩ (psiStarEnd ⟨m⟩ (LaurentSeries.fermBasis ℂ S))) = _
      simp [ContinuousLinearMap.comp_apply]
    rw [hcomp, psiCLM_comp_psiStarCLM_wedgeBasis, mayaMem_def, halfIntToSite_apply,
      S.occ_of_lt_zero (by dsimp; omega)]
    by_cases hm : -(m : ℤ) - 1 ∈ S.neg <;> simp [hm]
  have h2 (m : ℕ) : (psiStarEnd (-⟨m⟩) * psiEnd (-⟨m⟩)) (LaurentSeries.fermBasis ℂ S) =
      if (m : ℤ) ∈ S.holes then LaurentSeries.fermBasis ℂ S else 0 := by
    apply fockToHilbert_injective
    have hcomp : fockToHilbert
        ((psiStarEnd (-⟨m⟩) * psiEnd (-⟨m⟩)) (LaurentSeries.fermBasis ℂ S)) =
        (psiStarCLM (-⟨m⟩) ∘L psiCLM (-⟨m⟩)) (wedgeBasis S) := by
      change fockToHilbert (psiStarEnd (-⟨m⟩) (psiEnd (-⟨m⟩) (LaurentSeries.fermBasis ℂ S))) = _
      simp [ContinuousLinearMap.comp_apply]
    rw [hcomp, psiStarCLM_comp_psiCLM_wedgeBasis, mayaMem_def, halfIntToSite_neg,
      S.occ_of_nonneg (Int.natCast_nonneg m)]
    by_cases hm : (m : ℤ) ∈ S.holes <;> simp [hm]
  have hcard_sum {α : Type} [DecidableEq α] (e : ℕ ↪ α) (s : Finset α)
      (hs : ∀ x ∈ s, ∃ m < N, e m = x) :
      (∑ m ∈ Finset.range N, if e m ∈ s then LaurentSeries.fermBasis ℂ S else 0) =
        (s.card : ℂ) • LaurentSeries.fermBasis ℂ S := by
    rw [← Finset.sum_filter, Finset.sum_const, ← Finset.card_map e]
    have himeq : ((Finset.range N).filter (fun m ↦ e m ∈ s)).map e = s := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨_, ⟨_, hm⟩, hx⟩ ↦ hx ▸ hm, fun hx ↦ ?_⟩
      obtain ⟨m, hm, hmx⟩ := hs x hx; exact ⟨m, ⟨hm, hmx ▸ hx⟩, hmx⟩
    rw [himeq, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [chargeEnd_fermBasis, LaurentSeries.MayaState.charge_def, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, sub_smul]
  simp_rw [LinearMap.sub_apply, h1, h2]
  rw [Finset.sum_sub_distrib]
  congr 1
  · exact (hcard_sum ⟨fun m : ℕ ↦ -(m : ℤ) - 1, fun a b h ↦ by dsimp at h; omega⟩ S.neg
      fun x hx ↦ ⟨(-x - 1).toNat, by
        have := S.neg_lt x hx; have := LaurentSeries.neg_ge_neg_mayaBound S hx; omega,
        by change -((-x - 1).toNat : ℤ) - 1 = x; have := S.neg_lt x hx; omega⟩).symm
  · exact (hcard_sum ⟨fun m : ℕ ↦ (m : ℤ), fun a b h ↦ by dsimp at h; omega⟩ S.holes
      fun x hx ↦ ⟨x.toNat, by
        have := S.holes_nonneg x hx; have := LaurentSeries.holes_lt_mayaBound S hx; omega,
        by change (x.toNat : ℤ) = x; have := S.holes_nonneg x hx; omega⟩).symm
/-- Underlying Maya-state shift map sending site `n` to `n + m`. -/
def shiftMayaFun (m : ℤ) (S : LaurentSeries.MayaState) : LaurentSeries.MayaState where
  neg := (S.neg.image (· - m)).filter (· < 0) ∪
    (Finset.Ico (-m) 0).filter (fun x ↦ S.occ (x + m) = true)
  holes := (S.holes.image (· - m)).filter (0 ≤ ·) ∪
    (Finset.Ico 0 (-m)).filter (fun x ↦ S.occ (x + m) = false)
  neg_lt _ hx := (Finset.mem_union.mp hx).elim (fun h ↦ (Finset.mem_filter.mp h).2)
    fun h ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
  holes_nonneg _ hx := (Finset.mem_union.mp hx).elim (fun h ↦ (Finset.mem_filter.mp h).2)
    fun h ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1

private lemma occ_shiftMayaFun (m : ℤ) (S : LaurentSeries.MayaState) (n : ℤ) :
    (shiftMayaFun m S).occ n = S.occ (n + m) := by
  by_cases hn0 : n < 0
  · rw [LaurentSeries.MayaState.occ_of_lt_zero _ hn0, Bool.eq_iff_iff, decide_eq_true_iff]
    change n ∈ (S.neg.image (· - m)).filter (· < 0) ∪
      (Finset.Ico (-m) 0).filter (fun x ↦ S.occ (x + m) = true) ↔ S.occ (n + m) = true
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico,
      LaurentSeries.MayaState.occ_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨y, hy, hyx⟩, _⟩ | ⟨_, h⟩)
      · have hy_eq : y = n + m := by omega
        subst hy_eq; exact Or.inl ⟨S.neg_lt _ hy, hy⟩
      · exact h
    · rintro (⟨hnm, hx⟩ | ⟨hnm, hx⟩)
      · exact Or.inl ⟨⟨n + m, hx, by ring⟩, hn0⟩
      · exact Or.inr ⟨⟨by omega, hn0⟩, Or.inr ⟨hnm, hx⟩⟩
  · have hn0' : 0 ≤ n := not_lt.mp hn0
    rw [LaurentSeries.MayaState.occ_of_nonneg _ hn0', Bool.eq_iff_iff, decide_eq_true_iff]
    change n ∉ (S.holes.image (· - m)).filter (0 ≤ ·) ∪
      (Finset.Ico 0 (-m)).filter (fun x ↦ S.occ (x + m) = false) ↔ S.occ (n + m) = true
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, not_or,
      not_and]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · by_cases hnm : 0 ≤ n + m
      · rw [S.occ_iff]; refine Or.inr ⟨hnm, fun hm ↦ h1 ⟨n + m, hm, by ring⟩ hn0'⟩
      · have hne : S.occ (n + m) ≠ false := fun hf ↦ h2 ⟨hn0', by omega⟩ hf
        exact Bool.eq_true_of_not_eq_false hne
    · rintro ⟨y, hy, hyx⟩ _
      have hy_eq : y = n + m := by omega
      subst hy_eq; have h0 := S.holes_nonneg _ hy
      rw [S.occ_of_nonneg h0] at h; simp [hy] at h
    · intro hlt hf
      have : S.occ (n + m) = true := h
      rw [this] at hf; exact Bool.noConfusion hf

/-- Integer shift bijection $S \mapsto S + m$ on `LaurentSeries.MayaState` (`shiftMaya 1` sends
$s \mapsto s + 1$). -/
def shiftMaya (m : ℤ) : LaurentSeries.MayaState ≃ LaurentSeries.MayaState where
  toFun := shiftMayaFun m
  invFun := shiftMayaFun (-m)
  left_inv S := LaurentSeries.MayaState.ext_occ fun n ↦ by
    rw [occ_shiftMayaFun, occ_shiftMayaFun]; congr 1; omega
  right_inv S := LaurentSeries.MayaState.ext_occ fun n ↦ by
    rw [occ_shiftMayaFun, occ_shiftMayaFun]; congr 1; omega

/-- Site occupation indicator of `shiftMaya m S` at `n : ℤ`. -/
@[simp, grind =] theorem occ_shiftMaya (m : ℤ) (S : LaurentSeries.MayaState) (n : ℤ) :
    (shiftMaya m S).occ n = S.occ (n + m) :=
  occ_shiftMayaFun m S n

/-- Half-integer occupation indicator of `shiftMaya m S` at `k : HalfInt`. -/
@[simp, grind =] theorem mayaMem_shiftMaya (m : ℤ) (S : LaurentSeries.MayaState) (k : HalfInt) :
    mayaMem (shiftMaya m S) k = mayaMem S (k.addInt (-m)) := by
  rw [mayaMem_def, mayaMem_def, occ_shiftMaya, halfIntToSite_addInt]; congr 1; ring

/-- Shifting by `0` acts as the identity on `LaurentSeries.MayaState`. -/
@[simp, grind =] theorem shiftMaya_zero (S : LaurentSeries.MayaState) : shiftMaya 0 S = S :=
  LaurentSeries.MayaState.ext_occ fun n ↦ by simp

/-- Composition law `shiftMaya (m₁ + m₂) S = shiftMaya m₁ (shiftMaya m₂ S)`. -/
@[simp, grind =] theorem shiftMaya_add (m₁ m₂ : ℤ) (S : LaurentSeries.MayaState) :
    shiftMaya (m₁ + m₂) S = shiftMaya m₁ (shiftMaya m₂ S) :=
  LaurentSeries.MayaState.ext_occ fun n ↦ by simp [add_assoc]

/-- Inverse of `shiftMaya m` equals `shiftMaya (-m)`. -/
@[simp, grind =] theorem shiftMaya_symm_eq (m : ℤ) (S : LaurentSeries.MayaState) :
    (shiftMaya m).symm S = shiftMaya (-m) S := by rfl

/-- Shifting `chargeVacuum n` by `m` yields `chargeVacuum (n + m)`. -/
@[simp, grind =] theorem shiftMaya_chargeVacuum (m n : ℤ) :
    shiftMaya m (chargeVacuum n) = chargeVacuum (n + m) :=
  LaurentSeries.MayaState.ext_occ fun x ↦ by
    rw [occ_shiftMaya, occ_chargeVacuum, occ_chargeVacuum, decide_eq_decide]; omega

/-- Commutation of `shiftMaya m` with site insertion `insertSite n`. -/
theorem shiftMaya_insertSite (m : ℤ) (S : LaurentSeries.MayaState) (n : ℤ) :
    shiftMaya m (S.insertSite n) = (shiftMaya m S).insertSite (n - m) :=
  LaurentSeries.MayaState.ext_occ fun x ↦ by
    rw [occ_shiftMaya, LaurentSeries.MayaState.occ_insertSite,
      LaurentSeries.MayaState.occ_insertSite, occ_shiftMaya]
    by_cases h : x = n - m
    · subst h; simp
    · have hne : x + m ≠ n := fun heq ↦ h (by omega)
      simp [h, hne]

/-- Commutation of `shiftMaya m` with site erasure `eraseSite n`. -/
theorem shiftMaya_eraseSite (m : ℤ) (S : LaurentSeries.MayaState) (n : ℤ) :
    shiftMaya m (S.eraseSite n) = (shiftMaya m S).eraseSite (n - m) :=
  LaurentSeries.MayaState.ext_occ fun x ↦ by
    rw [occ_shiftMaya, LaurentSeries.MayaState.occ_eraseSite,
      LaurentSeries.MayaState.occ_eraseSite, occ_shiftMaya]
    by_cases h : x = n - m
    · subst h; simp
    · have hne : x + m ≠ n := fun heq ↦ h (by omega)
      simp [h, hne]

/-- Particle-count translation identity `(shiftMaya m S).countLt n = S.countLt (n + m)`. -/
theorem countLt_shiftMaya (m : ℤ) (S : LaurentSeries.MayaState) (n : ℤ) :
    (shiftMaya m S).countLt n = S.countLt (n + m) := by
  let a : ℤ := -(LaurentSeries.mayaBound S : ℤ) - m.natAbs -
    (LaurentSeries.mayaBound (shiftMaya m S) : ℤ) - 1
  have ha1 : ∀ x ∈ (shiftMaya m S).neg, a ≤ x := fun x hx ↦ by
    have := LaurentSeries.neg_ge_neg_mayaBound (shiftMaya m S) hx; dsimp [a]; omega
  have ha2 : ∀ x ∈ S.neg, a + m ≤ x := fun x hx ↦ by
    have := LaurentSeries.neg_ge_neg_mayaBound S hx; dsimp [a]; omega
  rw [(shiftMaya m S).countLt_eq_card_filter_Ico n ha1 (by dsimp [a]; omega),
    S.countLt_eq_card_filter_Ico (n + m) ha2 (by dsimp [a]; omega)]
  let f : ℤ → ℤ := (· + m)
  have hfinj : Function.Injective f := fun x y h ↦ by dsimp [f] at h; omega
  rw [← Finset.card_map ⟨f, hfinj⟩]; congr 1; ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_Ico, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨x, ⟨⟨_, _⟩, hocc⟩, hy⟩ ↦ ?_, fun ⟨⟨_, _⟩, hocc⟩ ↦ ?_⟩
  · dsimp [f] at hy; subst hy; exact ⟨⟨by omega, by omega⟩, by rwa [occ_shiftMaya] at hocc⟩
  · exact ⟨y - m, ⟨⟨by omega, by omega⟩, by rwa [occ_shiftMaya, sub_add_cancel]⟩,
      by dsimp [f]; omega⟩

private lemma shiftMaya_one_neg_holes (S : LaurentSeries.MayaState) :
    (shiftMaya 1 S).neg =
      S.neg.image (· - 1) ∪ (if 0 ∈ S.holes then ∅ else {-1}) ∧
    (shiftMaya 1 S).holes = (S.holes.erase 0).image (· - 1) := by
  refine ⟨Finset.ext fun x ↦ ?_, Finset.ext fun x ↦ ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image]
    have hxocc : x ∈ (shiftMaya 1 S).neg ↔ x < 0 ∧ (shiftMaya 1 S).occ x = true :=
      ⟨fun hx ↦ ⟨(shiftMaya 1 S).neg_lt x hx, by
        rw [(shiftMaya 1 S).occ_of_lt_zero ((shiftMaya 1 S).neg_lt x hx)]; exact decide_eq_true hx⟩,
        fun ⟨hx0, hocc⟩ ↦ by simpa [(shiftMaya 1 S).occ_of_lt_zero hx0] using hocc⟩
    rw [hxocc, occ_shiftMaya]
    by_cases h0 : 0 ∈ S.holes
    · simp only [h0, ↓reduceIte, Finset.notMem_empty, or_false]
      refine ⟨fun ⟨hx0, hocc⟩ ↦ ?_, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
      · have hx1 : x + 1 < 0 := by
          by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with h0' | hpos
          · rw [← h0', S.occ_of_nonneg le_rfl] at hocc; simp [h0] at hocc
          · omega
        exact ⟨x + 1, by simpa [S.occ_of_lt_zero hx1] using hocc, by ring⟩
      · subst hyx; have hy0 := S.neg_lt y hy
        exact ⟨by omega, by rw [sub_add_cancel, S.occ_of_lt_zero hy0]; exact decide_eq_true hy⟩
    · simp only [h0, ↓reduceIte, Finset.mem_singleton]
      refine ⟨fun ⟨hx0, hocc⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_ne x (-1) with rfl | hne
        · exact Or.inr rfl
        · have hx1 : x + 1 < 0 := by omega
          exact Or.inl ⟨x + 1, by simpa [S.occ_of_lt_zero hx1] using hocc, by ring⟩
      · rcases h with ⟨y, hy, rfl⟩ | rfl
        · have hy0 := S.neg_lt y hy
          exact ⟨by omega, by rw [sub_add_cancel, S.occ_of_lt_zero hy0]; exact decide_eq_true hy⟩
        · exact ⟨by omega, by rw [show (-1 : ℤ) + 1 = 0 by ring, S.occ_of_nonneg le_rfl]; simp [h0]⟩
  · simp only [Finset.mem_image, Finset.mem_erase]
    have hxocc : x ∈ (shiftMaya 1 S).holes ↔ 0 ≤ x ∧ (shiftMaya 1 S).occ x = false :=
      ⟨fun hx ↦ ⟨(shiftMaya 1 S).holes_nonneg x hx, by
        rw [(shiftMaya 1 S).occ_of_nonneg ((shiftMaya 1 S).holes_nonneg x hx)]
        exact decide_eq_false_iff_not.mpr (not_not.mpr hx)⟩,
        fun ⟨hx0, hocc⟩ ↦ by simpa [(shiftMaya 1 S).occ_of_nonneg hx0] using hocc⟩
    rw [hxocc, occ_shiftMaya]
    refine ⟨fun ⟨hx0, hocc⟩ ↦ ⟨x + 1, ⟨by omega, ?_⟩, by ring⟩, fun ⟨y, ⟨_, hy⟩, hyx⟩ ↦ ?_⟩
    · simpa [S.occ_of_nonneg (by omega : 0 ≤ x + 1)] using hocc
    · subst hyx; have hy_nonneg := S.holes_nonneg y hy
      exact ⟨by omega, by rw [sub_add_cancel, S.occ_of_nonneg hy_nonneg]; simp [hy]⟩

/-- Shifting a Maya state `S` by `m` adds `m` to its charge. -/
@[simp, grind =] theorem shiftMaya_charge (m : ℤ) (S : LaurentSeries.MayaState) :
    (shiftMaya m S).charge = S.charge + m := by
  have h1 (T : LaurentSeries.MayaState) : (shiftMaya 1 T).charge = T.charge + 1 := by
    obtain ⟨hneg, hholes⟩ := shiftMaya_one_neg_holes T
    have hinj : Function.Injective (fun x : ℤ ↦ x - 1) := fun a b h ↦ by dsimp at h; omega
    rw [LaurentSeries.MayaState.charge_def, LaurentSeries.MayaState.charge_def, hneg, hholes,
      Finset.card_image_of_injective _ hinj]
    by_cases h0 : 0 ∈ T.holes
    · simp only [h0, ↓reduceIte, Finset.union_empty, Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem h0]
      have hpos : 0 < T.holes.card := Finset.card_pos.mpr ⟨0, h0⟩; omega
    · have hdisj : Disjoint (T.neg.image (· - 1)) ({-1} : Finset ℤ) :=
        Finset.disjoint_singleton_right.mpr fun hm ↦ by
          obtain ⟨y, hy, hy1⟩ := Finset.mem_image.mp hm; have := T.neg_lt y hy; omega
      simp only [h0, ↓reduceIte, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        Finset.erase_eq_of_notMem h0, Finset.card_image_of_injective _ hinj]; omega
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, shiftMaya_add, h1, ih]; ring
  | pred k ih =>
    have h := h1 (shiftMaya (-(k : ℤ) - 1) S)
    rw [← shiftMaya_add, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring] at h; omega

/-- Algebraic shift endomorphism $R^m$ on `LaurentSeries.FermionFock ℂ` sending $v_S \mapsto
v_{S + m}$. -/
noncomputable def shiftEnd (m : ℤ) : Module.End ℂ (LaurentSeries.FermionFock ℂ) :=
  Finsupp.linearCombination ℂ fun S : LaurentSeries.MayaState ↦
    LaurentSeries.fermBasis ℂ (shiftMaya m S)

lemma shiftEnd_def (m : ℤ) : shiftEnd m = Finsupp.linearCombination ℂ fun S :
    LaurentSeries.MayaState ↦ LaurentSeries.fermBasis ℂ (shiftMaya m S) := by rfl

/-- Action of `shiftEnd m` on a single `Finsupp` basis term. -/
@[simp, grind =] theorem shiftEnd_single (m : ℤ) (S : LaurentSeries.MayaState) (c : ℂ) :
    shiftEnd m (Finsupp.single S c) = Finsupp.single (shiftMaya m S) c := by
  rw [shiftEnd_def, Finsupp.linearCombination_single, LaurentSeries.fermBasis_def,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Action of `shiftEnd m` on `fermBasis ℂ S`. -/
@[simp, grind =] theorem shiftEnd_fermBasis (m : ℤ) (S : LaurentSeries.MayaState) :
    shiftEnd m (LaurentSeries.fermBasis ℂ S) = LaurentSeries.fermBasis ℂ (shiftMaya m S) := by
  rw [LaurentSeries.fermBasis_def, shiftEnd_single, LaurentSeries.fermBasis_def]

/-- Unitary shift linear isometry equivalence $R^m$ on `WedgeHilbert`. -/
noncomputable def shiftEquiv (m : ℤ) : WedgeHilbert ≃ₗᵢ[ℂ] WedgeHilbert where
  toFun u :=
    ⟨fun S ↦ u (shiftMaya (-m) S), (memℓp_gen_iff (by norm_num)).mpr
      ((Equiv.summable_iff (shiftMaya (-m))).mpr ((lp.memℓp u).summable (by norm_num)))⟩
  invFun v :=
    ⟨fun S ↦ v (shiftMaya m S), (memℓp_gen_iff (by norm_num)).mpr
      ((Equiv.summable_iff (shiftMaya m)).mpr ((lp.memℓp v).summable (by norm_num)))⟩
  left_inv u := by
    ext S; change u (shiftMaya (-m) (shiftMaya m S)) = u S
    rw [← shiftMaya_add, neg_add_cancel, shiftMaya_zero]
  right_inv v := by
    ext S; change v (shiftMaya m (shiftMaya (-m) S)) = v S
    rw [← shiftMaya_add, add_neg_cancel, shiftMaya_zero]
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' u := by
    let v : WedgeHilbert := ⟨fun S ↦ u (shiftMaya (-m) S),
      (memℓp_gen_iff (by norm_num)).mpr
        ((Equiv.summable_iff (shiftMaya (-m))).mpr ((lp.memℓp u).summable (by norm_num)))⟩
    change ‖v‖ = ‖u‖
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
    simp only [ENNReal.toReal_ofNat] at h1 h2
    have hv_eval : ∀ S : LaurentSeries.MayaState, v S = u (shiftMaya (-m) S) := fun _ ↦ rfl
    have heq : ‖v‖ ^ (2 : ℝ) = ‖u‖ ^ (2 : ℝ) := by
      rw [h2, h1]; simp_rw [hv_eval]
      exact (shiftMaya (-m)).tsum_eq (fun S ↦ ‖u S‖ ^ (2 : ℝ))
    exact Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) (norm_nonneg v) (norm_nonneg u) heq

/-- Coordinate evaluation of `shiftEquiv m u` at a Maya state `S`. -/
@[grind =] theorem shiftEquiv_apply_eval (m : ℤ) (u : WedgeHilbert)
    (S : LaurentSeries.MayaState) : shiftEquiv m u S = u (shiftMaya (-m) S) := by rfl

/-- Coordinate evaluation of `(shiftEquiv m).symm v` at a Maya state `S`. -/
@[grind =] theorem shiftEquiv_symm_apply_eval (m : ℤ) (v : WedgeHilbert)
    (S : LaurentSeries.MayaState) : (shiftEquiv m).symm v S = v (shiftMaya m S) := by rfl

/-- Action of `shiftEquiv m` on an orthonormal basis vector `wedgeBasis S`. -/
@[simp, grind =] theorem shiftEquiv_wedgeBasis (m : ℤ) (S : LaurentSeries.MayaState) :
    shiftEquiv m (wedgeBasis S) = wedgeBasis (shiftMaya m S) := by
  ext S'; rw [shiftEquiv_apply_eval, wedgeBasis_apply, wedgeBasis_apply]
  have hiff : shiftMaya (-m) S' = S ↔ S' = shiftMaya m S := by
    rw [← shiftMaya_symm_eq m S']; exact (shiftMaya m).symm_apply_eq
  by_cases h1 : shiftMaya (-m) S' = S
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

/-- Action of `shiftEquiv m` on the charged vacuum vector `vacuumVec n`. -/
@[simp, grind =] theorem shiftEquiv_vacuumVec (m n : ℤ) :
    shiftEquiv m (vacuumVec n) = vacuumVec (n + m) := by
  rw [vacuumVec_def, shiftEquiv_wedgeBasis, shiftMaya_chargeVacuum, vacuumVec_def]

/-- Bounded shift operator $R := \mathrm{shiftEquiv}\ 1$ on `WedgeHilbert`. -/
noncomputable def shiftCLM : WedgeHilbert →L[ℂ] WedgeHilbert :=
  (shiftEquiv 1).toLinearIsometry.toContinuousLinearMap
lemma shiftCLM_def : shiftCLM = (shiftEquiv 1).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Application identity `shiftCLM u = shiftEquiv 1 u`. -/
@[grind =] theorem shiftCLM_apply (u : WedgeHilbert) : shiftCLM u = shiftEquiv 1 u := by rfl

/-- Shift intertwining $R \psi_k = \psi_{k + 1} R$ on `WedgeHilbert`. -/
@[simp, grind =] theorem shiftEquiv_one_psiCLM (k : HalfInt) (u : WedgeHilbert) :
    shiftEquiv 1 (psiCLM k u) = psiCLM (k.addInt 1) (shiftEquiv 1 u) := by
  ext S'; rw [shiftEquiv_apply_eval, psiCLM_apply_eval, psiCLM_apply_eval]
  rw [show mayaMem (shiftMaya (-1) S') k = mayaMem S' (k.addInt 1) by
    rw [mayaMem_shiftMaya, neg_neg]]
  split_ifs with h
  · rw [shiftEquiv_apply_eval, halfIntToSite_addInt]
    have hstate : (shiftMaya (-1) S').eraseSite (halfIntToSite k) =
        shiftMaya (-1) (S'.eraseSite (halfIntToSite k - 1)) := by
      rw [shiftMaya_eraseSite]; congr 1; omega
    have hcnt : ((shiftMaya (-1) S').eraseSite (halfIntToSite k)).countLt (halfIntToSite k) =
        (S'.eraseSite (halfIntToSite k - 1)).countLt (halfIntToSite k - 1) := by
      rw [hstate, countLt_shiftMaya, ← sub_eq_add_neg]
    rw [hcnt, congrArg u hstate]
  · rfl

/-- Shift intertwining $R \psi_k^* = \psi_{k + 1}^* R$ on `WedgeHilbert`. -/
@[simp, grind =] theorem shiftEquiv_one_psiStarCLM (k : HalfInt) (u : WedgeHilbert) :
    shiftEquiv 1 (psiStarCLM k u) = psiStarCLM (k.addInt 1) (shiftEquiv 1 u) := by
  ext S'; rw [shiftEquiv_apply_eval, psiStarCLM_apply_eval, psiStarCLM_apply_eval]
  rw [show mayaMem (shiftMaya (-1) S') k = mayaMem S' (k.addInt 1) by
    rw [mayaMem_shiftMaya, neg_neg]]
  split_ifs with h
  · rw [shiftEquiv_apply_eval, halfIntToSite_addInt]
    have hstate : (shiftMaya (-1) S').insertSite (halfIntToSite k) =
        shiftMaya (-1) (S'.insertSite (halfIntToSite k - 1)) := by
      rw [shiftMaya_insertSite]; congr 1; omega
    have hcnt : ((shiftMaya (-1) S').insertSite (halfIntToSite k)).countLt (halfIntToSite k) =
        (S'.insertSite (halfIntToSite k - 1)).countLt (halfIntToSite k - 1) := by
      rw [hstate, countLt_shiftMaya, ← sub_eq_add_neg]
    rw [hcnt, congrArg u hstate]
  · rfl

/-- Bosonic mode operator $\alpha_n$ on `LaurentSeries.FermionFock ℂ`, coinciding with
`LaurentSeries.fermJ ℂ n`. -/
noncomputable def alphaEnd (n : ℤ) : Module.End ℂ (LaurentSeries.FermionFock ℂ) :=
  LaurentSeries.fermJ ℂ n
lemma alphaEnd_def (n : ℤ) : alphaEnd n = LaurentSeries.fermJ ℂ n := by rfl

private lemma alphaEnd_single_eq_sum_Ico (n : ℤ) (S : LaurentSeries.MayaState) (c : ℂ)
    {a b : ℤ} (ha : a ≤ -(LaurentSeries.mayaBound S : ℤ))
    (hb1 : (LaurentSeries.mayaBound S : ℤ) ≤ b) (hb2 : (LaurentSeries.mayaBound S : ℤ) ≤ b + n) :
    alphaEnd n (Finsupp.single S c) =
      ∑ m ∈ Finset.Ico a b, LaurentSeries.fermNormalPair ℂ (m + n) m (Finsupp.single S c) :=
  LaurentSeries.fermJ_single_eq_sum_Ico ℂ n S c ha hb1 hb2

/-- Finite-window mode formula for $\alpha_n = \sum_{k \in \mathbb{Z}'} \psi_{k-n} \psi_k^*$
when `n ≠ 0` on any basis vector `fermBasis ℂ S`. -/
theorem alphaEnd_apply_basis_of_ne_zero {n : ℤ} (hn : n ≠ 0) (S : LaurentSeries.MayaState)
    {a b : ℕ} (ha : LaurentSeries.mayaBound S + n.natAbs ≤ a)
    (hb : LaurentSeries.mayaBound S + n.natAbs ≤ b) :
    alphaEnd n (LaurentSeries.fermBasis ℂ S) =
      ∑ k ∈ (Finset.Ico (-(a : ℤ)) (b : ℤ)).map ⟨halfIntToSite.symm, halfIntToSite.symm.injective⟩,
        (psiEnd (k.addInt (-n)) * psiStarEnd k) (LaurentSeries.fermBasis ℂ S) := by
  have hnat : -n ≤ (n.natAbs : ℤ) := by
    have := Int.natCast_natAbs n; rcases le_abs.mp (le_abs_self (-n)) <;> omega
  rw [LaurentSeries.fermBasis_def, alphaEnd_single_eq_sum_Ico n S 1
    (a := -(a : ℤ)) (b := (b : ℤ)) (by omega) (by omega) (by omega), Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Function.Embedding.coeFn_mk, psiEnd_def, psiStarEnd_def, halfIntToSite_addInt,
    Equiv.apply_symm_apply, sub_neg_eq_add, LaurentSeries.fermNormalPair_def,
    ite_eq_right (by omega)]

/-- Heisenberg commutation relation $[\alpha_n, \alpha_m] = n \delta_{n,-m}$. -/
theorem lie_alphaEnd (n m : ℤ) :
    ⁅alphaEnd n, alphaEnd m⁆ = if n + m = 0 then (n : ℂ) • 1 else 0 := by
  rw [alphaEnd_def, alphaEnd_def, LaurentSeries.lie_fermJ]

private lemma lie_fermNormalPair_left_sub (a b : ℤ)
    (X : Module.End ℂ (LaurentSeries.FermionFock ℂ)) :
    ⁅LaurentSeries.fermNormalPair ℂ a b, X⁆ =
      ⁅LaurentSeries.fermCreate ℂ a * LaurentSeries.fermAnnih ℂ b, X⁆ := by
  rw [LaurentSeries.fermNormalPair_eq_sub]; split_ifs
  · rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, one_mul, mul_one, sub_sub_sub_cancel_right]
  · rw [sub_zero]

private lemma lie_fermJ_of_single_term (n : ℤ) (X Y : Module.End ℂ (LaurentSeries.FermionFock ℂ))
    (k : ℤ) (hk : ∀ i : ℤ, ⁅LaurentSeries.fermNormalPair ℂ (i + n) i, X⁆ = if i = k then Y else 0)
    (hX : ∀ S : LaurentSeries.MayaState,
      ∃ B : ℕ, k ∈ Finset.Ico (-(B : ℤ)) (B : ℤ) ∧
        (LaurentSeries.fermJ ℂ n * X) (Finsupp.single S 1) =
          ∑ i ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
            (LaurentSeries.fermNormalPair ℂ (i + n) i * X) (Finsupp.single S 1) ∧
        (X * LaurentSeries.fermJ ℂ n) (Finsupp.single S 1) =
          ∑ i ∈ Finset.Ico (-(B : ℤ)) (B : ℤ),
            (X * LaurentSeries.fermNormalPair ℂ (i + n) i) (Finsupp.single S 1)) :
    ⁅LaurentSeries.fermJ ℂ n, X⁆ = Y := by
  refine Finsupp.lhom_ext fun S c ↦ ?_
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]; congr 1
  obtain ⟨B, hkI, h1, h2⟩ := hX S
  rw [Ring.lie_def, LinearMap.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
  simp_rw [← LinearMap.sub_apply, ← Ring.lie_def, hk]
  rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd hkI h)]; simp

private lemma lie_fermJ_fermCreate (n m : ℤ) :
    ⁅LaurentSeries.fermJ ℂ n, LaurentSeries.fermCreate ℂ m⁆ =
      LaurentSeries.fermCreate ℂ (m + n) := by
  refine lie_fermJ_of_single_term n _ _ m (fun i ↦ ?_) fun S ↦ ?_
  · rw [lie_fermNormalPair_left_sub, Ring.lie_def]
    let A := LaurentSeries.fermCreate ℂ (i + n)
    let C := LaurentSeries.fermAnnih ℂ i
    let D := LaurentSeries.fermCreate ℂ m
    have hCD : C * D = (if m = i then 1 else 0) - D * C :=
      eq_sub_of_add_eq' (LaurentSeries.fermCreate_mul_fermAnnih_add ℂ m i)
    have hAD : A * D = -(D * A) :=
      eq_neg_of_add_eq_zero_left (LaurentSeries.fermCreate_mul_fermCreate_add ℂ (i + n) m)
    change A * C * D - D * (A * C) = _
    rw [mul_assoc A C D, hCD, mul_sub, ← mul_assoc A D C, hAD, neg_mul (D * A) C,
      sub_neg_eq_add, mul_assoc D A C, add_sub_cancel_right]
    by_cases him : i = m
    · subst him; simp [A]
    · simp [him, Ne.symm him]
  · let B := max (LaurentSeries.mayaBound S) (LaurentSeries.mayaBound (S.insertSite m)) +
      n.natAbs + m.natAbs + 2
    refine ⟨B, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · change LaurentSeries.fermJ ℂ n (LaurentSeries.fermCreate ℂ m (Finsupp.single S 1)) = _
      rw [LaurentSeries.fermCreate_single]
      split_ifs with hocc
      · rw [map_smul, LaurentSeries.fermJ_single_eq_sum_Ico ℂ n (S.insertSite m) 1
          (a := -(B : ℤ)) (b := (B : ℤ)) (by omega) (by omega) (by omega), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change _ = LaurentSeries.fermNormalPair ℂ (i + n) i
          (LaurentSeries.fermCreate ℂ m (Finsupp.single S 1))
        rw [LaurentSeries.fermCreate_single, ite_eq_left hocc, map_smul]
      · simp only [map_zero]; simp [mul_apply_eq_comp, LaurentSeries.fermCreate_single, hocc]
    · change LaurentSeries.fermCreate ℂ m (LaurentSeries.fermJ ℂ n (Finsupp.single S 1)) = _
      rw [LaurentSeries.fermJ_single_eq_sum_Ico ℂ n S 1
        (a := -(B : ℤ)) (b := (B : ℤ)) (by omega) (by omega) (by omega), map_sum]; rfl

private lemma lie_fermJ_fermAnnih (n m : ℤ) :
    ⁅LaurentSeries.fermJ ℂ n, LaurentSeries.fermAnnih ℂ m⁆ =
      -LaurentSeries.fermAnnih ℂ (m - n) := by
  refine lie_fermJ_of_single_term n _ _ (m - n) (fun i ↦ ?_) fun S ↦ ?_
  · rw [lie_fermNormalPair_left_sub, Ring.lie_def]
    let A := LaurentSeries.fermCreate ℂ (i + n)
    let C := LaurentSeries.fermAnnih ℂ i
    let D := LaurentSeries.fermAnnih ℂ m
    have hCD : C * D = -(D * C) :=
      eq_neg_of_add_eq_zero_left (LaurentSeries.fermAnnih_mul_fermAnnih_add ℂ i m)
    have hDA : D * A = (if i + n = m then 1 else 0) - A * D :=
      eq_sub_of_add_eq' (LaurentSeries.fermCreate_mul_fermAnnih_add ℂ (i + n) m)
    change A * C * D - D * (A * C) = _
    rw [mul_assoc A C D, hCD, mul_neg A (D * C), ← mul_assoc A D C, ← mul_assoc D A C, hDA,
      sub_mul]
    by_cases him : i = m - n
    · subst him; rw [sub_add_cancel, ite_eq_left rfl, ite_eq_left rfl, one_mul, mul_assoc A D C]
      abel
    · have hne : i + n ≠ m := fun h ↦ him (by omega)
      rw [ite_eq_right him, ite_eq_right hne, zero_mul, mul_assoc A D C]; abel
  · let B := max (LaurentSeries.mayaBound S) (LaurentSeries.mayaBound (S.eraseSite m)) +
      n.natAbs + m.natAbs + 2
    refine ⟨B, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · change LaurentSeries.fermJ ℂ n (LaurentSeries.fermAnnih ℂ m (Finsupp.single S 1)) = _
      rw [LaurentSeries.fermAnnih_single]
      split_ifs with hocc
      · rw [map_smul, LaurentSeries.fermJ_single_eq_sum_Ico ℂ n (S.eraseSite m) 1
          (a := -(B : ℤ)) (b := (B : ℤ)) (by omega) (by omega) (by omega), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change _ = LaurentSeries.fermNormalPair ℂ (i + n) i
          (LaurentSeries.fermAnnih ℂ m (Finsupp.single S 1))
        rw [LaurentSeries.fermAnnih_single, ite_eq_left hocc, map_smul]
      · simp only [map_zero]; simp [mul_apply_eq_comp, LaurentSeries.fermAnnih_single, hocc]
    · change LaurentSeries.fermAnnih ℂ m (LaurentSeries.fermJ ℂ n (Finsupp.single S 1)) = _
      rw [LaurentSeries.fermJ_single_eq_sum_Ico ℂ n S 1
        (a := -(B : ℤ)) (b := (B : ℤ)) (by omega) (by omega) (by omega), map_sum]; rfl

/-- Mode-vertex commutation $[\alpha_n, \psi_i] = \psi_{i - n}$ (mode form of
$[\alpha_n, \psi(z)] = z^n \psi(z)$). -/
theorem lie_alphaEnd_psiEnd (n : ℤ) (i : HalfInt) :
    ⁅alphaEnd n, psiEnd i⁆ = psiEnd (i.addInt (-n)) := by
  rw [alphaEnd_def, psiEnd_def, psiEnd_def, lie_fermJ_fermCreate, halfIntToSite_addInt,
    sub_neg_eq_add]

/-- Mode-vertex commutation $[\alpha_n, \psi_j^*] = -\psi_{j + n}^*$ (mode form of
$[\alpha_n, \psi^*(w)] = -w^n \psi^*(w)$). -/
theorem lie_alphaEnd_psiStarEnd (n : ℤ) (j : HalfInt) :
    ⁅alphaEnd n, psiStarEnd j⁆ = -psiStarEnd (j.addInt n) := by
  rw [alphaEnd_def, psiStarEnd_def, psiStarEnd_def, lie_fermJ_fermAnnih, halfIntToSite_addInt]

/-- Positive bosonic modes annihilate every charged vacuum: $\alpha_n v_m = 0$ for $n > 0$. -/
theorem alphaEnd_pos_chargeVacuum {n : ℤ} (hn : 0 < n) (m : ℤ) :
    alphaEnd n (LaurentSeries.fermBasis ℂ (chargeVacuum m)) = 0 := by
  let S := chargeVacuum m
  rw [LaurentSeries.fermBasis_def, alphaEnd_single_eq_sum_Ico n S 1
    (a := -(LaurentSeries.mayaBound S : ℤ)) (b := (LaurentSeries.mayaBound S : ℤ))
    le_rfl le_rfl (by omega)]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [LaurentSeries.fermNormalPair_def, ite_eq_right (by omega), mul_apply_eq_comp,
    LaurentSeries.fermAnnih_single]
  change LaurentSeries.fermCreate ℂ (x + n)
    (if S.occ x = true then (-1 : ℂ) ^ S.countLt x • Finsupp.single (S.eraseSite x) 1 else 0) = 0
  rw [occ_chargeVacuum]
  by_cases hx : -m ≤ x
  · rw [ite_eq_left (by simp [hx]), map_smul, LaurentSeries.fermCreate_single,
      LaurentSeries.MayaState.occ_eraseSite_of_ne _ (by omega), occ_chargeVacuum,
      ite_eq_right (by simp; omega), smul_zero]
  · rw [ite_eq_right (by simp [hx]), map_zero]

/-- Shift invariance of bosonic modes for `n ≠ 0`: $R^m \alpha_n = \alpha_n R^m$. -/
theorem shiftEnd_comp_alphaEnd {m n : ℤ} (hn : n ≠ 0) :
    shiftEnd m ∘ₗ alphaEnd n = alphaEnd n ∘ₗ shiftEnd m := by
  refine Finsupp.lhom_ext fun S c ↦ ?_
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]; congr 1
  simp only [LinearMap.comp_apply, shiftEnd_single]
  let B := max (LaurentSeries.mayaBound S) (LaurentSeries.mayaBound (shiftMaya m S)) +
    m.natAbs + n.natAbs + 2
  rw [alphaEnd_single_eq_sum_Ico n S 1 (a := -(B : ℤ)) (b := (B : ℤ))
      (by omega) (by omega) (by omega),
    alphaEnd_single_eq_sum_Ico n (shiftMaya m S) 1 (a := -(B : ℤ) - m) (b := (B : ℤ) - m)
      (by omega) (by omega) (by omega), map_sum]
  let f : ℤ → ℤ := fun x ↦ x - m
  have hfinj : Function.Injective f := fun a b h ↦ by dsimp [f] at h; omega
  have hIco : Finset.Ico (-(B : ℤ) - m) ((B : ℤ) - m) =
      (Finset.Ico (-(B : ℤ)) (B : ℤ)).map ⟨f, hfinj⟩ := by
    ext y; simp only [Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hy ↦ ⟨y + m, ⟨by omega, by omega⟩, by dsimp [f]; omega⟩,
      fun ⟨x, hx, hxy⟩ ↦ by subst hxy; dsimp [f]; omega⟩
  rw [hIco, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Function.Embedding.coeFn_mk, LaurentSeries.fermNormalPair_def,
    LaurentSeries.fermNormalPair_def, ite_eq_right (by omega), ite_eq_right (by omega)]
  change shiftEnd m ((LaurentSeries.fermCreate ℂ (x + n) * LaurentSeries.fermAnnih ℂ x)
      (Finsupp.single S 1)) =
    (LaurentSeries.fermCreate ℂ (x - m + n) * LaurentSeries.fermAnnih ℂ (x - m))
      (Finsupp.single (shiftMaya m S) 1)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LaurentSeries.fermAnnih_single,
    LaurentSeries.fermAnnih_single, occ_shiftMaya, sub_add_cancel]
  by_cases hx : S.occ x = true
  · rw [ite_eq_left hx, ite_eq_left hx, map_smul, map_smul, map_smul,
      LaurentSeries.fermCreate_single, LaurentSeries.fermCreate_single,
      LaurentSeries.MayaState.occ_eraseSite_of_ne _ (by omega),
      LaurentSeries.MayaState.occ_eraseSite_of_ne _ (by omega), occ_shiftMaya,
      show x - m + n + m = x + n by ring]
    by_cases hxn : S.occ (x + n) = false
    · rw [ite_eq_left hxn, ite_eq_left hxn, map_smul, shiftEnd_single]
      have harg : shiftMaya m ((S.eraseSite x).insertSite (x + n)) =
          ((shiftMaya m S).eraseSite (x - m)).insertSite (x - m + n) := by
        rw [shiftMaya_insertSite, shiftMaya_eraseSite]; congr 1; ring
      have hcnt1 : ((shiftMaya m S).eraseSite (x - m)).countLt (x - m + n) =
          (S.eraseSite x).countLt (x + n) := by
        rw [← shiftMaya_eraseSite, countLt_shiftMaya]; congr 1; ring
      have hcnt2 : (shiftMaya m S).countLt (x - m) = S.countLt x := by
        rw [countLt_shiftMaya]; congr 1; ring
      rw [harg, hcnt1, hcnt2]
    · rw [ite_eq_right hxn, ite_eq_right hxn, map_zero, smul_zero, smul_zero]
  · rw [ite_eq_right hx, ite_eq_right hx, map_zero, map_zero, map_zero]

/-! ### 4. Grand-canonical energy `mayaEnergy` -/

/-- Grand-canonical energy $H_0(S) = \sum_{k \in S^+} k + \sum_{k \in S^-} (-k)$ of `S`. -/
noncomputable def mayaEnergy (S : LaurentSeries.MayaState) : ℝ :=
  (∑ m ∈ S.neg, (halfIntToSite.symm m).toReal) +
    (∑ m ∈ S.holes, -(halfIntToSite.symm m).toReal)

lemma mayaEnergy_def (S : LaurentSeries.MayaState) :
    mayaEnergy S = (∑ m ∈ S.neg, (halfIntToSite.symm m).toReal) +
      (∑ m ∈ S.holes, -(halfIntToSite.symm m).toReal) := by rfl

private lemma site_energy_eq (m : ℤ) : (halfIntToSite.symm m).toReal = -(m : ℝ) - 1 / 2 := by
  rw [HalfInt.toReal_def, halfIntToSite_symm_apply]; push_cast; ring

/-- Nonnegativity `0 ≤ mayaEnergy S` of the grand-canonical energy for every Maya state `S`. -/
theorem mayaEnergy_nonneg (S : LaurentSeries.MayaState) : 0 ≤ mayaEnergy S := by
  rw [mayaEnergy_def]; simp_rw [site_energy_eq]
  refine add_nonneg (Finset.sum_nonneg fun m hm ↦ ?_) (Finset.sum_nonneg fun m hm ↦ ?_)
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by have := S.neg_lt m hm; omega : m ≤ -1)
    linarith
  · have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast S.holes_nonneg m hm
    linarith

private lemma mayaEnergy_shiftMaya_succ (S : LaurentSeries.MayaState) :
    mayaEnergy (shiftMaya 1 S) = mayaEnergy S + (S.charge : ℝ) + 1 / 2 := by
  obtain ⟨hneg, hholes⟩ := shiftMaya_one_neg_holes S
  have hinj : Function.Injective (fun x : ℤ ↦ x - 1) := fun a b h ↦ by dsimp at h; omega
  rw [mayaEnergy_def, mayaEnergy_def, hneg, hholes, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
    LaurentSeries.MayaState.charge_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  simp_rw [site_energy_eq]
  have hneg_sum : ∑ x ∈ S.neg, (-((x - 1 : ℤ) : ℝ) - 1 / 2) =
      (∑ x ∈ S.neg, (-(x : ℝ) - 1 / 2)) + (S.neg.card : ℝ) := by
    have hc : (S.neg.card : ℝ) = ∑ _x ∈ S.neg, (1 : ℝ) := by simp
    rw [hc, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by push_cast; ring
  have hholes_base : ∑ x ∈ S.holes.erase 0, (-(-((x - 1 : ℤ) : ℝ) - 1 / 2)) =
      (∑ x ∈ S.holes.erase 0, (-(-(x : ℝ) - 1 / 2))) - ((S.holes.erase 0).card : ℝ) := by
    have hc : ((S.holes.erase 0).card : ℝ) = ∑ _x ∈ S.holes.erase 0, (1 : ℝ) := by simp
    rw [hc, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by push_cast; ring
  simp_rw [hholes_base]
  by_cases h0 : 0 ∈ S.holes
  · have hsplit := Finset.add_sum_erase S.holes (fun x : ℤ ↦ -(-(x : ℝ) - 1 / 2)) h0
    have hcard : ((S.holes.erase 0).card : ℝ) = (S.holes.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem h0, Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0⟩), Nat.cast_one]
    simp only [h0, ↓reduceIte, Finset.union_empty, Int.cast_zero, neg_zero, zero_sub, neg_neg]
      at hsplit ⊢
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), hneg_sum]; linarith
  · have hdisj : Disjoint (S.neg.image (· - 1)) ({-1} : Finset ℤ) :=
      Finset.disjoint_singleton_right.mpr fun hm ↦ by
        obtain ⟨y, hy, hy1⟩ := Finset.mem_image.mp hm; have := S.neg_lt y hy; omega
    simp only [h0, ↓reduceIte, Finset.sum_union hdisj, Finset.sum_singleton,
      Finset.erase_eq_of_notMem h0]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), hneg_sum]; push_cast; linarith

private lemma mayaEnergy_shiftMaya (m : ℤ) (S : LaurentSeries.MayaState) :
    mayaEnergy (shiftMaya m S) = mayaEnergy S + (m : ℝ) * (S.charge : ℝ) + (m : ℝ) ^ 2 / 2 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, shiftMaya_add, mayaEnergy_shiftMaya_succ,
      shiftMaya_charge, ih]; push_cast; ring
  | pred k ih =>
    have h1 := mayaEnergy_shiftMaya_succ (shiftMaya (-(k : ℤ) - 1) S)
    rw [← shiftMaya_add, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring, shiftMaya_charge] at h1
    push_cast at h1 ih ⊢; linarith

/-- Grand-canonical energy of the charge-`n` vacuum equals `n^2 / 2`. -/
@[simp, grind =] theorem mayaEnergy_chargeVacuum (n : ℤ) :
    mayaEnergy (chargeVacuum n) = (n : ℝ) ^ 2 / 2 := by
  have hvac : mayaEnergy LaurentSeries.MayaState.vacuum = 0 := by simp [mayaEnergy_def]
  rw [← zero_add n, ← shiftMaya_chargeVacuum, chargeVacuum_zero, mayaEnergy_shiftMaya, hvac,
    LaurentSeries.MayaState.vacuum_charge]; simp

private lemma mayaEnergy_mayaOfYoungDiagram (μ : YoungDiagram) :
    mayaEnergy (LaurentSeries.mayaOfYoungDiagram μ) = (μ.card : ℝ) := by
  let S := LaurentSeries.mayaOfYoungDiagram μ
  let R := μ.colLen 0
  let seq : ℕ → ℤ := fun j ↦ (j : ℤ) - (μ.rowLen j : ℤ)
  have hseq_inj : Function.Injective seq := fun a b hab ↦ by
    dsimp [seq] at hab; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      [have := μ.rowLen_anti a b hlt.le; have := μ.rowLen_anti b a hgt.le] <;> omega
  let img := (Finset.range R).image seq
  have hneg : S.neg = img.filter (· < 0) := rfl
  have hholes : S.holes = Finset.Ico 0 (R : ℤ) \ img := rfl
  rw [mayaEnergy_def, hneg, hholes]; simp_rw [site_energy_eq]
  have hs1 := Finset.sum_filter_add_sum_filter_not img (· < 0) (fun x : ℤ ↦ -(x : ℝ) - 1 / 2)
  have hs2 := Finset.sum_filter_add_sum_filter_not (Finset.Ico 0 (R : ℤ)) (· ∈ img)
    (fun x : ℤ ↦ (x : ℝ) + 1 / 2)
  have hmid_set : img.filter (fun x ↦ ¬x < 0) = (Finset.Ico 0 (R : ℤ)).filter (· ∈ img) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨fun ⟨hx, hge⟩ ↦ ?_, fun ⟨⟨hx0, _⟩, hx⟩ ↦ ⟨hx, by omega⟩⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_range] at hj
    exact ⟨⟨by omega, by dsimp [seq]; omega⟩, hx⟩
  have hmid_sum : ∑ x ∈ (Finset.Ico 0 (R : ℤ)).filter (· ∈ img), ((x : ℝ) + 1 / 2) =
      -(∑ x ∈ img.filter (fun x ↦ ¬x < 0), (-(x : ℝ) - 1 / 2)) := by
    rw [hmid_set, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hholes_set : (Finset.Ico 0 (R : ℤ)).filter (· ∉ img) = Finset.Ico 0 (R : ℤ) \ img := by
    ext x; simp [Finset.mem_sdiff]
  have hIco : Finset.Ico 0 (R : ℤ) = (Finset.range R).map Nat.castEmbedding := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨x.toNat, by omega, by omega⟩, fun ⟨_, _, h⟩ ↦ by subst h; omega⟩
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hseq_inj h)] at hs1
  rw [hholes_set, hIco, Finset.sum_map] at hs2; rw [hIco] at hmid_sum
  simp only [Nat.castEmbedding_apply] at hs2
  have htot : (∑ x ∈ Finset.range R, (-(seq x : ℝ) - 1 / 2)) +
      ∑ x ∈ Finset.range R, (((x : ℤ) : ℝ) + 1 / 2) = (μ.card : ℝ) := by
    rw [μ.card_eq_sum_range_rowLen le_rfl, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [seq]; push_cast; ring
  have hsum_holes : ∑ x ∈ Finset.Ico 0 (R : ℤ) \ img, (-(-(x : ℝ) - 1 / 2)) =
      ∑ x ∈ Finset.Ico 0 (R : ℤ) \ img, ((x : ℝ) + 1 / 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_holes, hIco]; linarith

/-- Energy of a shifted Young-diagram Maya state:
`mayaEnergy (shiftMaya n (mayaOfYoungDiagram μ)) = μ.card + n^2 / 2`. -/
theorem mayaEnergy_shiftMaya_mayaOfYoungDiagram (μ : YoungDiagram) (n : ℤ) :
    mayaEnergy (shiftMaya n (LaurentSeries.mayaOfYoungDiagram μ)) =
      (μ.card : ℝ) + (n : ℝ) ^ 2 / 2 := by
  rw [mayaEnergy_shiftMaya, LaurentSeries.mayaOfYoungDiagram_charge, Int.cast_zero, mul_zero,
    add_zero, mayaEnergy_mayaOfYoungDiagram]

private lemma mayaEnergy_eraseSite {S : LaurentSeries.MayaState} {x : ℤ} (hx : S.occ x = true) :
    mayaEnergy (S.eraseSite x) =
      mayaEnergy S + (if x < 0 then -(-(x : ℝ) - 1 / 2) else (x : ℝ) + 1 / 2) := by
  rw [mayaEnergy_def, mayaEnergy_def]; simp_rw [site_energy_eq]
  change (∑ m ∈ (if x < 0 then S.neg.erase x else S.neg), (-(m : ℝ) - 1 / 2)) +
      (∑ m ∈ (if x < 0 then S.holes else insert x S.holes), (-(-(m : ℝ) - 1 / 2))) = _
  by_cases hx0 : x < 0
  · have hxneg : x ∈ S.neg := by simpa [S.occ_of_lt_zero hx0] using hx
    simp only [hx0, ↓reduceIte, ← Finset.add_sum_erase S.neg _ hxneg]; ring
  · have hx0' : 0 ≤ x := not_lt.mp hx0
    have hxh : x ∉ S.holes := by simpa [S.occ_of_nonneg hx0'] using hx
    simp only [hx0, ↓reduceIte, Finset.sum_insert hxh]; ring

private lemma mayaEnergy_hop {S : LaurentSeries.MayaState} {x y : ℤ} (hx : S.occ x = true)
    (hy : (S.eraseSite x).occ y = false) :
    mayaEnergy ((S.eraseSite x).insertSite y) = mayaEnergy S + ((x : ℝ) - (y : ℝ)) := by
  have hins := mayaEnergy_eraseSite (S := (S.eraseSite x).insertSite y) (x := y)
    ((S.eraseSite x).occ_insertSite_self y)
  rw [(S.eraseSite x).eraseSite_insertSite_of_occ_eq_false hy, mayaEnergy_eraseSite hx] at hins
  split_ifs at hins ⊢ <;> linarith

private lemma mem_support_sum {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) {a : α} (ha : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert i s his ih =>
    rw [Finset.sum_insert his] at ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with hi | hs
    · exact ⟨i, Finset.mem_insert_self i s, hi⟩
    · obtain ⟨j, hj, hja⟩ := ih hs; exact ⟨j, Finset.mem_insert_of_mem hj, hja⟩

/-- Bosonic mode `alphaEnd n` (`n ≠ 0`) shifts `mayaEnergy` by `-n` on every state in the support
of `alphaEnd n (fermBasis ℂ S)`. -/
theorem mayaEnergy_of_mem_support_alphaEnd {n : ℤ} (hn : n ≠ 0)
    (S S' : LaurentSeries.MayaState)
    (hS' : S' ∈ (alphaEnd n (LaurentSeries.fermBasis ℂ S)).support) :
    mayaEnergy S' = mayaEnergy S - (n : ℝ) := by
  let B : ℕ := max (LaurentSeries.mayaBound S) (LaurentSeries.mayaBound S') + n.natAbs + 2
  rw [LaurentSeries.fermBasis_def, alphaEnd_single_eq_sum_Ico n S 1
    (a := -(B : ℤ)) (b := (B : ℤ)) (by omega) (by omega) (by omega)] at hS'
  obtain ⟨x, _, hS'f⟩ := mem_support_sum (Finset.Ico (-(B : ℤ)) (B : ℤ))
    (fun m ↦ LaurentSeries.fermNormalPair ℂ (m + n) m (Finsupp.single S 1)) hS'
  rw [LaurentSeries.fermNormalPair_def, ite_eq_right (by omega), mul_apply_eq_comp,
    LaurentSeries.fermAnnih_single] at hS'f
  by_cases hxocc : S.occ x = true
  · rw [ite_eq_left hxocc, map_smul, LaurentSeries.fermCreate_single] at hS'f
    by_cases hxn : (S.eraseSite x).occ (x + n) = false
    · rw [ite_eq_left hxn, Finsupp.smul_single, Finsupp.smul_single] at hS'f
      have hS'_eq : S' = (S.eraseSite x).insertSite (x + n) := by
        by_contra hne
        rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hS'f; exact hS'f rfl
      rw [hS'_eq, mayaEnergy_hop hxocc hxn]; push_cast; ring
    · rw [ite_eq_right hxn, smul_zero, Finsupp.support_zero] at hS'f; simp at hS'f
  · rw [ite_eq_right hxocc, map_zero, Finsupp.support_zero] at hS'f; simp at hS'f

end Papers.arxiv_2403_18141
