module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent

import Mathlib.Data.Nat.Choose.Sum

/-!
# $\Delta$-Locally Nilpotent Modules and Algebras

This module formalizes Section 1.1–1.2 of V. V. Bavula, arXiv:2406.07569v1, under
standard Lean axioms:

1. **$\Delta$-locally nilpotent modules**: iterated endomorphism sets $\Delta^i$, the ascending
   $\Delta$-locally nilpotent filtration $N_\Delta(M)_i = \mathrm{ann}_M(\Delta^{i+1})$, the
   $\Delta$-locally nilpotent submodule $N_\Delta(M) = \bigcup_{i \ge 0} N_\Delta(M)_i$, restriction
   of $\Delta$ to $N_\Delta(M)$, the shift-operator counterexample showing that individual local
   nilpotence does not imply joint $\Delta$-local nilpotence, and the finite commuting
   characterization.
2. **Noncommutative $A$-derivations and $\Delta$-locally nilpotent algebras**: relative
   $A$-derivations $\mathrm{Der}_A(E)$, the iterated Leibniz binomial identity, the constant
   subalgebra $E^\Delta$, the subalgebra and ascending order filtration on $N_\Delta(E)$, the
   order function $\mathrm{ord}$, and inner derivations $\mathrm{ad}_a$.

## Main declarations

- `Papers.«arxiv-2406.07569».endSetPow`,
  `Papers.«arxiv-2406.07569».locNilpotentSubmoduleFiltration`,
  `Papers.«arxiv-2406.07569».locNilpotentSubmodule`,
  `Papers.«arxiv-2406.07569».IsLocNilpotentModule`, `Papers.«arxiv-2406.07569».IsLocNilpotentEnd`,
  `Papers.«arxiv-2406.07569».not_isLocNilpotentModule_shiftPair`,
  `Papers.«arxiv-2406.07569».isLocNilpotentModule_iff_forall_isLocNilpotentEnd_of_finite`.
- `Papers.«arxiv-2406.07569».IsRelDerivation`, `Papers.«arxiv-2406.07569».algConstants`,
  `Papers.«arxiv-2406.07569».locNilpotentAlgFiltration`,
  `Papers.«arxiv-2406.07569».locNilpotentAlg`,
  `Papers.«arxiv-2406.07569».locNilpotentAlgZeroSubalgebra`,
  `Papers.«arxiv-2406.07569».locNilpotentOrd`,
  `Papers.«arxiv-2406.07569».derivation_pow_mul`, `Papers.«arxiv-2406.07569».innerDer`.

## Source correspondence

- Source preprint: V. V. Bavula, arXiv:2406.07569v1 (`main.tex` lines 1155–1235).
- Module definitions & shift example: `endSetPow`, `locNilpotentSubmoduleFiltration`,
  `locNilpotentSubmodule`, `shiftDeltaPlus`, `shiftDeltaMinus`,
  `not_isLocNilpotentModule_shiftPair`.
- `\label{b1Jan20}`: `isLocNilpotentModule_iff_forall_isLocNilpotentEnd_of_finite`.
- `\label{dnab}`: `derivation_pow_mul`.
- `\label{A23Dec19}`: `locNilpotentAlg`, `locNilpotentAlgFiltration_zero_eq_algConstants`,
  `mul_mem_locNilpotentAlgFiltration`, `apply_mem_locNilpotentAlgFiltration_of_succ`.

## Formalization notes

None in this module; see `Papers/arxiv-2406.07569/IdealStructure.lean` and
`Papers/arxiv-2406.07569/README.md`.
-/

public section

namespace Papers.arxiv_2406_07569

/-! ### 1. $\Delta$-locally nilpotent modules -/

section LocNilpotentModule

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- The $n$-fold product set $\Delta^n = \{\delta_1 \cdots \delta_n \mid \delta_j \in \Delta\}$. -/
@[expose] def endSetPow (Δ : Set (Module.End A M)) : ℕ → Set (Module.End A M)
  | 0 => {1}
  | n + 1 => {T | ∃ δ ∈ Δ, ∃ S ∈ endSetPow Δ n, T = δ * S}

/-- Definitional unfolding of `endSetPow` at `0`. -/
lemma endSetPow_zero (Δ : Set (Module.End A M)) : endSetPow Δ 0 = {1} := rfl

/-- Recursive unfolding of `endSetPow` at `n + 1`. -/
lemma endSetPow_succ (Δ : Set (Module.End A M)) (n : ℕ) :
    endSetPow Δ (n + 1) = {T | ∃ δ ∈ Δ, ∃ S ∈ endSetPow Δ n, T = δ * S} := rfl

/-- Membership in `endSetPow Δ n` coincides with being a length-`n` list product from `Δ`. -/
theorem mem_endSetPow_iff {Δ : Set (Module.End A M)} {n : ℕ} {T : Module.End A M} :
    T ∈ endSetPow Δ n ↔
      ∃ w : List (Module.End A M), w.length = n ∧ (∀ δ ∈ w, δ ∈ Δ) ∧ w.prod = T := by
  induction n generalizing T with
  | zero =>
    rw [endSetPow_zero, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨[], rfl, by simp, h.symm⟩, ?_⟩
    rintro ⟨w, hlen, -, h⟩
    rw [← h, List.length_eq_zero_iff.mp hlen, List.prod_nil]
  | succ n ih =>
    rw [endSetPow_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨δ, hδ, S, hS, rfl⟩
      obtain ⟨w, hlen, hw, rfl⟩ := (ih (T := S)).mp hS
      exact ⟨δ :: w, by simp [hlen], fun γ hγ ↦ (List.mem_cons.mp hγ).elim (· ▸ hδ) (hw γ),
        by simp⟩
    · rintro ⟨w, hlen, hw, rfl⟩
      cases w with
      | nil => simp at hlen
      | cons δ ws =>
        exact ⟨δ, hw δ List.mem_cons_self, ws.prod, (ih (T := ws.prod)).mpr
          ⟨ws, by simpa using hlen, fun γ hγ ↦ hw γ (List.mem_cons_of_mem δ hγ), rfl⟩,
          by simp⟩

/-- The $i$-th step $N_\Delta(M)_i = \mathrm{ann}_M(\Delta^{i+1})$. -/
@[expose] def locNilpotentSubmoduleFiltration (Δ : Set (Module.End A M)) (i : ℕ) :
    Submodule A M where
  carrier := {m : M | ∀ T ∈ endSetPow Δ (i + 1), T m = 0}
  zero_mem' := by intro T _; exact map_zero T
  add_mem' := by intro x y hx hy T hT; rw [map_add, hx T hT, hy T hT, add_zero]
  smul_mem' := by intro a x hx T hT; rw [map_smul, hx T hT, smul_zero]

/-- Definitional unfolding of `locNilpotentSubmoduleFiltration`. -/
lemma locNilpotentSubmoduleFiltration_def (Δ : Set (Module.End A M)) (i : ℕ) :
    (locNilpotentSubmoduleFiltration Δ i : Set M) =
      {m : M | ∀ T ∈ endSetPow Δ (i + 1), T m = 0} := rfl

/-- Membership characterization for `locNilpotentSubmoduleFiltration`. -/
@[simp, grind =]
theorem mem_locNilpotentSubmoduleFiltration_iff {Δ : Set (Module.End A M)} {i : ℕ} {m : M} :
    m ∈ locNilpotentSubmoduleFiltration Δ i ↔ ∀ T ∈ endSetPow Δ (i + 1), T m = 0 := Iff.rfl

/-- Zero-step characterization: $m \in N_\Delta(M)_0 \iff \forall \delta \in \Delta, \delta(m) = 0$.
-/
theorem mem_locNilpotentSubmoduleFiltration_zero_iff {Δ : Set (Module.End A M)} {m : M} :
    m ∈ locNilpotentSubmoduleFiltration Δ 0 ↔ ∀ δ ∈ Δ, δ m = 0 := by
  refine ⟨fun h δ hδ ↦ h δ ⟨δ, hδ, 1, rfl, mul_one δ⟩, fun h T ⟨δ, hδ, S, hS, hT⟩ ↦ ?_⟩
  rw [endSetPow_zero, Set.mem_singleton_iff] at hS
  rw [hT, hS, mul_one, h δ hδ]

/-- Successor-step characterization:
$m \in N_\Delta(M)_{i+1} \iff \forall \delta \in \Delta, \delta(m) \in N_\Delta(M)_i$. -/
theorem mem_locNilpotentSubmoduleFiltration_succ_iff {Δ : Set (Module.End A M)} {i : ℕ} {m : M} :
    m ∈ locNilpotentSubmoduleFiltration Δ (i + 1) ↔
      ∀ δ ∈ Δ, δ m ∈ locNilpotentSubmoduleFiltration Δ i := by
  rw [mem_locNilpotentSubmoduleFiltration_iff]
  refine ⟨fun h δ hδ T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · obtain ⟨w, hlen, hw, rfl⟩ := mem_endSetPow_iff.mp hT
    have hT' : (w ++ [δ]).prod ∈ endSetPow Δ (i + 2) := mem_endSetPow_iff.mpr
      ⟨w ++ [δ], by simp [hlen], fun γ hγ ↦ (List.mem_append.mp hγ).elim (hw γ)
        (fun h1 ↦ (List.mem_singleton.mp h1) ▸ hδ), rfl⟩
    simpa [List.prod_append, Module.End.mul_eq_comp] using h _ hT'
  · obtain ⟨w, hlen, hw, rfl⟩ := mem_endSetPow_iff.mp hT
    rcases w.eq_nil_or_concat with rfl | ⟨ws, δ, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append] at hlen hw ⊢
      have hws : ws.prod ∈ endSetPow Δ (i + 1) := mem_endSetPow_iff.mpr
        ⟨ws, by simpa using hlen, fun γ hγ ↦ hw γ (List.mem_append_left _ hγ), rfl⟩
      have hδmem : δ ∈ Δ := hw δ (List.mem_append_right ws (List.mem_singleton.mpr rfl))
      simpa [List.prod_append, Module.End.mul_eq_comp] using h δ hδmem ws.prod hws

/-- Identification with `Module.End.wordKer` at `i + 1`. -/
theorem locNilpotentSubmoduleFiltration_eq_wordKer (Δ : Set (Module.End A M)) (i : ℕ) :
    locNilpotentSubmoduleFiltration Δ i =
      Module.End.wordKer (Subtype.val : Δ → Module.End A M) (i + 1) := by
  induction i with
  | zero =>
    ext m
    rw [mem_locNilpotentSubmoduleFiltration_zero_iff, Module.End.mem_wordKer_succ]
    simp
  | succ i ih =>
    ext m
    rw [mem_locNilpotentSubmoduleFiltration_succ_iff, Module.End.mem_wordKer_succ, ih]
    simp

/-- Monotonicity of `locNilpotentSubmoduleFiltration Δ`. -/
theorem locNilpotentSubmoduleFiltration_mono (Δ : Set (Module.End A M)) :
    Monotone (locNilpotentSubmoduleFiltration Δ) := fun _ _ hij ↦ by
  rw [locNilpotentSubmoduleFiltration_eq_wordKer, locNilpotentSubmoduleFiltration_eq_wordKer]
  exact Module.End.monotone_wordKer _ (Nat.succ_le_succ hij)

/-- Step-down property: $\delta(N_\Delta(M)_{i+1}) \le N_\Delta(M)_i$ for $\delta \in \Delta$. -/
theorem apply_mem_locNilpotentSubmoduleFiltration_of_succ {Δ : Set (Module.End A M)} {i : ℕ}
    {m : M} (hm : m ∈ locNilpotentSubmoduleFiltration Δ (i + 1)) {δ : Module.End A M}
    (hδ : δ ∈ Δ) : δ m ∈ locNilpotentSubmoduleFiltration Δ i :=
  mem_locNilpotentSubmoduleFiltration_succ_iff.mp hm δ hδ

/-- Every $\delta \in \Delta$ annihilates $N_\Delta(M)_0$. -/
theorem apply_eq_zero_of_mem_locNilpotentSubmoduleFiltration_zero {Δ : Set (Module.End A M)}
    {m : M} (hm : m ∈ locNilpotentSubmoduleFiltration Δ 0) {δ : Module.End A M} (hδ : δ ∈ Δ) :
    δ m = 0 :=
  mem_locNilpotentSubmoduleFiltration_zero_iff.mp hm δ hδ

/-- The $\Delta$-locally nilpotent submodule $N_\Delta(M) = \bigcup_{i \ge 0} N_\Delta(M)_i$. -/
@[expose] def locNilpotentSubmodule (Δ : Set (Module.End A M)) : Submodule A M :=
  ⨆ i : ℕ, locNilpotentSubmoduleFiltration Δ i

/-- Definitional unfolding of `locNilpotentSubmodule`. -/
lemma locNilpotentSubmodule_def (Δ : Set (Module.End A M)) :
    locNilpotentSubmodule Δ = ⨆ i : ℕ, locNilpotentSubmoduleFiltration Δ i := rfl

/-- Membership characterization for `locNilpotentSubmodule Δ`. -/
@[simp, grind =]
theorem mem_locNilpotentSubmodule_iff {Δ : Set (Module.End A M)} {m : M} :
    m ∈ locNilpotentSubmodule Δ ↔ ∃ i : ℕ, m ∈ locNilpotentSubmoduleFiltration Δ i := by
  rw [locNilpotentSubmodule_def,
    Submodule.mem_iSup_of_directed _ (locNilpotentSubmoduleFiltration_mono Δ).directed_le]

/-- Every $\delta \in \Delta$ leaves `locNilpotentSubmodule Δ` invariant. -/
theorem locNilpotentSubmodule_mem_invtSubmodule {Δ : Set (Module.End A M)} {δ : Module.End A M}
    (hδ : δ ∈ Δ) : locNilpotentSubmodule Δ ∈ δ.invtSubmodule := by
  intro m hm
  change δ m ∈ locNilpotentSubmodule Δ
  obtain ⟨i, hi⟩ := mem_locNilpotentSubmodule_iff.mp (show m ∈ locNilpotentSubmodule Δ from hm)
  rcases i with _ | i
  · exact mem_locNilpotentSubmodule_iff.mpr ⟨0, by
      rw [apply_eq_zero_of_mem_locNilpotentSubmoduleFiltration_zero hi hδ]; exact zero_mem _⟩
  · exact mem_locNilpotentSubmodule_iff.mpr
      ⟨i, apply_mem_locNilpotentSubmoduleFiltration_of_succ hi hδ⟩

/-- An $A$-module $M$ is $\Delta$-locally nilpotent (`IsLocNilpotentModule Δ`) if
$M = N_\Delta(M)$. -/
@[expose] def IsLocNilpotentModule (Δ : Set (Module.End A M)) : Prop :=
  locNilpotentSubmodule Δ = ⊤

/-- Definitional unfolding of `IsLocNilpotentModule`. -/
lemma isLocNilpotentModule_def (Δ : Set (Module.End A M)) :
    IsLocNilpotentModule Δ = (locNilpotentSubmodule Δ = ⊤) := rfl

/-- Characterization of `IsLocNilpotentModule`. -/
@[grind =]
theorem isLocNilpotentModule_iff {Δ : Set (Module.End A M)} :
    IsLocNilpotentModule Δ ↔ ∀ m : M, ∃ i : ℕ, ∀ T ∈ endSetPow Δ (i + 1), T m = 0 := by
  rw [isLocNilpotentModule_def, Submodule.eq_top_iff']
  exact forall_congr' fun _ ↦ mem_locNilpotentSubmodule_iff

/-- An endomorphism $f$ is locally nilpotent (`IsLocNilpotentEnd f`) if
$M = \bigcup_{i \ge 0} \ker_M(f^{i+1})$. -/
@[expose] def IsLocNilpotentEnd (f : Module.End A M) : Prop :=
  ⨆ i : ℕ, LinearMap.ker (f ^ (i + 1)) = ⊤

/-- Definitional unfolding of `IsLocNilpotentEnd`. -/
lemma isLocNilpotentEnd_def (f : Module.End A M) :
    IsLocNilpotentEnd f = (⨆ i : ℕ, LinearMap.ker (f ^ (i + 1)) = ⊤) := rfl

/-- Pointwise annihilation characterization of `IsLocNilpotentEnd f`. -/
theorem isLocNilpotentEnd_iff {f : Module.End A M} :
    IsLocNilpotentEnd f ↔ ∀ m : M, ∃ i : ℕ, (f ^ (i + 1)) m = 0 := by
  have hmono : Monotone (fun i : ℕ ↦ LinearMap.ker (f ^ (i + 1))) := fun _ _ hij _ hm ↦
    Module.End.pow_map_zero_of_le (Nat.succ_le_succ hij) hm
  rw [isLocNilpotentEnd_def, Submodule.eq_top_iff']
  exact forall_congr' fun _ ↦ Submodule.mem_iSup_of_directed _ hmono.directed_le

/-- Power-index annihilation equivalence for `IsLocNilpotentEnd`. -/
theorem isLocNilpotentEnd_iff_exists_pow {f : Module.End A M} :
    IsLocNilpotentEnd f ↔ ∀ m : M, ∃ i : ℕ, (f ^ i) m = 0 := by
  rw [isLocNilpotentEnd_iff]
  refine ⟨fun h m ↦ (h m).elim fun i hi ↦ ⟨i + 1, hi⟩, fun h m ↦ ?_⟩
  obtain ⟨i, hi⟩ := h m
  rcases i with _ | i
  · rw [pow_zero, Module.End.one_eq_id, LinearMap.id_apply] at hi
    exact ⟨0, by rw [hi, map_zero]⟩
  · exact ⟨i, hi⟩

/-- Restriction of $\delta \in \Delta$ to `locNilpotentSubmodule Δ`. -/
def restrictToLocNilpotentSubmodule {Δ : Set (Module.End A M)} {δ : Module.End A M}
    (hδ : δ ∈ Δ) : Module.End A (locNilpotentSubmodule Δ) :=
  δ.restrict (locNilpotentSubmodule_mem_invtSubmodule hδ)

/-- The set $\Delta'$ of restrictions of $\delta \in \Delta$ to `locNilpotentSubmodule Δ`. -/
def restrictedEndSet (Δ : Set (Module.End A M)) :
    Set (Module.End A (locNilpotentSubmodule Δ)) :=
  {f | ∃ (δ : Module.End A M) (hδ : δ ∈ Δ), f = restrictToLocNilpotentSubmodule hδ}

private lemma restrictedEndSet_pow_apply {Δ : Set (Module.End A M)} {n : ℕ}
    {S : Module.End A (locNilpotentSubmodule Δ)} (hS : S ∈ endSetPow (restrictedEndSet Δ) n) :
    ∃ T ∈ endSetPow Δ n, ∀ m : locNilpotentSubmodule Δ, (S m : M) = T m := by
  induction n generalizing S with
  | zero => rw [endSetPow_zero, Set.mem_singleton_iff] at hS; subst hS; exact ⟨1, rfl, fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨f, ⟨δ, hδ, rfl⟩, S₀, hS₀, rfl⟩ := hS
    obtain ⟨T₀, hT₀, hval⟩ := ih hS₀
    exact ⟨δ * T₀, ⟨δ, hδ, T₀, hT₀, rfl⟩, fun m ↦ by
      change δ (S₀ m : M) = δ (T₀ (m : M)); rw [hval m]⟩

/-- The $\Delta$-locally nilpotent submodule $N_\Delta(M)$ is $\Delta'$-locally nilpotent. -/
theorem isLocNilpotentModule_restrictedEndSet (Δ : Set (Module.End A M)) :
    IsLocNilpotentModule (restrictedEndSet Δ) := by
  rw [isLocNilpotentModule_iff]
  rintro ⟨m, hm⟩
  obtain ⟨i, hi⟩ := mem_locNilpotentSubmodule_iff.mp hm
  refine ⟨i, fun S hS ↦ ?_⟩
  obtain ⟨T, hT, hval⟩ := restrictedEndSet_pow_apply hS
  exact Subtype.ext ((hval ⟨m, hm⟩).trans (hi T hT))

/-- If $M$ is $\Delta$-locally nilpotent, every $\delta \in \Delta$ is locally nilpotent. -/
theorem IsLocNilpotentModule.isLocNilpotentEnd {Δ : Set (Module.End A M)}
    (hM : IsLocNilpotentModule Δ) {δ : Module.End A M} (hδ : δ ∈ Δ) : IsLocNilpotentEnd δ := by
  rw [isLocNilpotentEnd_iff]
  intro m
  obtain ⟨i, hi⟩ := isLocNilpotentModule_iff.mp hM m
  exact ⟨i, hi (δ ^ (i + 1)) (mem_endSetPow_iff.mpr
    ⟨List.replicate (i + 1) δ, by simp, fun γ hγ ↦ (List.mem_replicate.mp hγ).2 ▸ hδ, by simp⟩)⟩

end LocNilpotentModule

section ShiftCounterexample

private def shiftPlusFun (A : Type*) [Ring A] (n : ℕ) (v : Fin n → A) : Fin n → A :=
  fun j ↦ if hj : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else 0

private def shiftMinusFun (A : Type*) [Ring A] (n : ℕ) (v : Fin n → A) : Fin n → A :=
  fun j ↦ if hj : j.1 + 1 < n then v ⟨j.1 + 1, hj⟩ else 0

/-- Forward shift $\delta_+(e_i) = e_{i+1}$ ($\delta_+(e_{n-1}) = 0$) on $\mathrm{Fin}\; n \to A$.
-/
def shiftDeltaPlus (A : Type*) [Ring A] (n : ℕ) : Module.End A (Fin n → A) where
  toFun := shiftPlusFun A n
  map_add' := by intro u v; ext j; dsimp [shiftPlusFun]; split_ifs <;> simp
  map_smul' := by intro a v; ext j; dsimp [shiftPlusFun]; split_ifs <;> simp

/-- Backward shift $\delta_-(e_i) = e_{i-1}$ ($\delta_-(e_0) = 0$) on $\mathrm{Fin}\; n \to A$.
-/
def shiftDeltaMinus (A : Type*) [Ring A] (n : ℕ) : Module.End A (Fin n → A) where
  toFun := shiftMinusFun A n
  map_add' := by intro u v; ext j; dsimp [shiftMinusFun]; split_ifs <;> simp
  map_smul' := by intro a v; ext j; dsimp [shiftMinusFun]; split_ifs <;> simp

private lemma shiftDeltaPlus_pow_apply (A : Type*) [Ring A] (n k : ℕ) (v : Fin n → A)
    (j : Fin n) :
    ((shiftDeltaPlus A n ^ k) v) j = if hk : k ≤ j.1 then v ⟨j.1 - k, by omega⟩ else 0 := by
  induction k generalizing j with
  | zero => simp [Fin.eta]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change shiftPlusFun A n ((shiftDeltaPlus A n ^ k) v) j = _
    dsimp [shiftPlusFun]
    by_cases hj : 0 < j.1
    · rw [dite_eq_left hj, ih ⟨j.1 - 1, by omega⟩]
      by_cases hk : k + 1 ≤ j.1
      · have hk1 : k ≤ (⟨j.1 - 1, by omega⟩ : Fin n).1 := by dsimp; omega
        rw [dite_eq_left hk1, dite_eq_left hk]
        exact congrArg v (Fin.ext (by dsimp; omega))
      · have hk1 : ¬ k ≤ (⟨j.1 - 1, by omega⟩ : Fin n).1 := by dsimp; omega
        rw [dite_eq_right hk1, dite_eq_right hk]
    · have hk : ¬ k + 1 ≤ j.1 := by omega
      rw [dite_eq_right hj, dite_eq_right hk]

private lemma shiftDeltaMinus_pow_apply (A : Type*) [Ring A] (n k : ℕ) (v : Fin n → A)
    (j : Fin n) :
    ((shiftDeltaMinus A n ^ k) v) j = if hk : j.1 + k < n then v ⟨j.1 + k, hk⟩ else 0 := by
  induction k generalizing j with
  | zero => simp [Fin.eta]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change shiftMinusFun A n ((shiftDeltaMinus A n ^ k) v) j = _
    dsimp [shiftMinusFun]
    by_cases hj : j.1 + 1 < n
    · rw [dite_eq_left hj, ih ⟨j.1 + 1, hj⟩]
      by_cases hk : j.1 + (k + 1) < n
      · have hk1 : (⟨j.1 + 1, hj⟩ : Fin n).1 + k < n := by dsimp; omega
        rw [dite_eq_left hk1, dite_eq_left hk]
        exact congrArg v (Fin.ext (by dsimp; omega))
      · have hk1 : ¬ (⟨j.1 + 1, hj⟩ : Fin n).1 + k < n := by dsimp; omega
        rw [dite_eq_right hk1, dite_eq_right hk]
    · have hk : ¬ j.1 + (k + 1) < n := by omega
      rw [dite_eq_right hj, dite_eq_right hk]

/-- Both $\delta_+$ and $\delta_-$ are nilpotent of index $n$ on $\mathrm{Fin}\; n \to A$. -/
theorem shiftDelta_pow_eq_zero (A : Type*) [Ring A] (n : ℕ) :
    shiftDeltaPlus A n ^ n = 0 ∧ shiftDeltaMinus A n ^ n = 0 := by
  refine ⟨LinearMap.ext fun v ↦ funext fun j ↦ ?_, LinearMap.ext fun v ↦ funext fun j ↦ ?_⟩
  · have := j.isLt; rw [shiftDeltaPlus_pow_apply]; exact dite_eq_right (by omega)
  · have := j.isLt; rw [shiftDeltaMinus_pow_apply]; exact dite_eq_right (by omega)

/-- Both $\delta_+$ and $\delta_-$ are locally nilpotent on $\mathrm{Fin}\; n \to A$. -/
theorem isLocNilpotentEnd_shiftDelta (A : Type*) [Ring A] (n : ℕ) :
    IsLocNilpotentEnd (shiftDeltaPlus A n) ∧ IsLocNilpotentEnd (shiftDeltaMinus A n) := by
  obtain ⟨hp, hm⟩ := shiftDelta_pow_eq_zero A n
  rw [isLocNilpotentEnd_iff_exists_pow, isLocNilpotentEnd_iff_exists_pow]
  exact ⟨fun _ ↦ ⟨n, by simp [hp]⟩, fun _ ↦ ⟨n, by simp [hm]⟩⟩

private lemma shift_Eplus_apply (A : Type*) [Ring A] (n : ℕ) (v : Fin n → A) (j : Fin n) :
    ((shiftDeltaPlus A n * shiftDeltaMinus A n) v) j = if 0 < j.1 then v j else 0 := by
  change shiftPlusFun A n (shiftMinusFun A n v) j = _
  dsimp [shiftPlusFun, shiftMinusFun]
  have hjlt := j.isLt
  by_cases hj : 0 < j.1
  · have h1 : (⟨j.1 - 1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
    rw [dite_eq_left hj, dite_eq_left h1, ite_eq_left hj]
    exact congrArg v (Fin.ext (by dsimp; omega))
  · rw [dite_eq_right hj, ite_eq_right hj]

private lemma shift_Eminus_apply (A : Type*) [Ring A] (n : ℕ) (v : Fin n → A) (j : Fin n) :
    ((shiftDeltaMinus A n * shiftDeltaPlus A n) v) j = if j.1 + 1 < n then v j else 0 := by
  change shiftMinusFun A n (shiftPlusFun A n v) j = _
  dsimp [shiftMinusFun, shiftPlusFun]

/-- $E_+ = \delta_+ \delta_-$ and $E_- = \delta_- \delta_+$ are nonzero idempotents on
$\mathrm{Fin}\; n \to A$ whenever $A$ is nontrivial and $n \ge 2$. -/
theorem shift_idempotents_nontrivial {A : Type*} [Ring A] [Nontrivial A] {n : ℕ} (hn : 2 ≤ n) :
    let Eplus := shiftDeltaPlus A n * shiftDeltaMinus A n
    let Eminus := shiftDeltaMinus A n * shiftDeltaPlus A n
    IsIdempotentElem Eplus ∧ Eplus ≠ 0 ∧ IsIdempotentElem Eminus ∧ Eminus ≠ 0 := by
  intro Eplus Eminus
  refine ⟨?_, fun h0 ↦ ?_, ?_, fun h0 ↦ ?_⟩
  · refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    rw [mul_apply_eq_comp, shift_Eplus_apply, shift_Eplus_apply]
    split_ifs <;> rfl
  · have hval := congrFun (LinearMap.congr_fun h0 (fun _ ↦ 1)) ⟨1, by omega⟩
    rw [shift_Eplus_apply, ite_eq_left (by simp)] at hval
    exact one_ne_zero hval
  · refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    rw [mul_apply_eq_comp, shift_Eminus_apply, shift_Eminus_apply]
    split_ifs <;> rfl
  · have hval := congrFun (LinearMap.congr_fun h0 (fun _ ↦ 1)) ⟨0, by omega⟩
    rw [shift_Eminus_apply, ite_eq_left (by dsimp; omega)] at hval
    exact one_ne_zero hval

private lemma pair_pow_mem_endSetPow {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {Δ : Set (Module.End A M)} {a b : Module.End A M} (ha : a ∈ Δ) (hb : b ∈ Δ) (k : ℕ) :
    (a * b) ^ k ∈ endSetPow Δ (2 * k) := by
  induction k with
  | zero => simp [endSetPow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ', endSetPow_succ]
    exact ⟨a, ha, b * (a * b) ^ k, ⟨b, hb, _, ih, rfl⟩, by rw [mul_assoc]⟩

/-- **Shift-operator counterexample**: for any nontrivial ring $A$ and $n \ge 2$,
$\Delta = \{\delta_+, \delta_-\}$ consists of locally nilpotent endomorphisms of
$\mathrm{Fin}\; n \to A$, yet $N_\Delta(\mathrm{Fin}\; n \to A) = \bot$. -/
theorem not_isLocNilpotentModule_shiftPair {A : Type*} [Ring A] [Nontrivial A] {n : ℕ}
    (hn : 2 ≤ n) :
    locNilpotentSubmodule {shiftDeltaPlus A n, shiftDeltaMinus A n} = ⊥ ∧
      ¬ IsLocNilpotentModule {shiftDeltaPlus A n, shiftDeltaMinus A n} := by
  let Eplus := shiftDeltaPlus A n * shiftDeltaMinus A n
  let Eminus := shiftDeltaMinus A n * shiftDeltaPlus A n
  obtain ⟨hp_idem, -, hm_idem, -⟩ := shift_idempotents_nontrivial (A := A) hn
  have idem_pow : ∀ {E : Module.End A (Fin n → A)}, IsIdempotentElem E →
      ∀ k : ℕ, 1 ≤ k → E ^ k = E := fun hE k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [pow_succ, ih (by omega), hE.eq]
  have hbot : locNilpotentSubmodule {shiftDeltaPlus A n, shiftDeltaMinus A n} = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨i, hi⟩ := mem_locNilpotentSubmodule_iff.mp hv
    have hi' := locNilpotentSubmoduleFiltration_mono _ (show i ≤ 2 * i + 1 by omega) hi
    have hEp : Eplus v = 0 := by
      have hm : Eplus ^ (i + 1) ∈
          endSetPow {shiftDeltaPlus A n, shiftDeltaMinus A n} (2 * (i + 1)) :=
        pair_pow_mem_endSetPow (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (i + 1)
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega] at hm
      have h0 := hi' _ hm
      rwa [idem_pow hp_idem (i + 1) (by omega)] at h0
    have hEm : Eminus v = 0 := by
      have hm : Eminus ^ (i + 1) ∈
          endSetPow {shiftDeltaPlus A n, shiftDeltaMinus A n} (2 * (i + 1)) :=
        pair_pow_mem_endSetPow (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          (Set.mem_insert _ _) (i + 1)
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega] at hm
      have h0 := hi' _ hm
      rwa [idem_pow hm_idem (i + 1) (by omega)] at h0
    ext j
    by_cases hj0 : 0 < j.1
    · have h0 := congrFun hEp j
      rw [shift_Eplus_apply, ite_eq_left hj0] at h0
      exact h0
    · have hj1 : j.1 + 1 < n := by omega
      have h0 := congrFun hEm j
      rw [shift_Eminus_apply, ite_eq_left hj1] at h0
      exact h0
  refine ⟨hbot, fun hloc ↦ ?_⟩
  rw [isLocNilpotentModule_def, hbot] at hloc
  have hmem : (fun _ : Fin n ↦ (1 : A)) ∈ (⊥ : Submodule A (Fin n → A)) :=
    hloc ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem ⟨0, by omega⟩)

end ShiftCounterexample

section LocNilpotentModuleFinite

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

private lemma factor_pow_count_of_commute [DecidableEq (Module.End A M)]
    {Δ : Set (Module.End A M)} (hcomm : Δ.Pairwise Commute) (δ₀ : Module.End A M)
    (w : List (Module.End A M)) (hw : ∀ δ ∈ w, δ ∈ Δ) :
    ∃ u : List (Module.End A M), (∀ δ ∈ u, δ ∈ Δ) ∧
      w.prod = u.prod * δ₀ ^ (w.countP (fun γ ↦ decide (γ = δ₀))) := by
  induction w with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a ws ih =>
    obtain ⟨u, huΔ, hprod⟩ := ih (fun γ hγ ↦ hw γ (List.mem_cons_of_mem a hγ))
    have haΔ : a ∈ Δ := hw a List.mem_cons_self
    by_cases haδ : a = δ₀
    · subst haδ
      refine ⟨u, huΔ, ?_⟩
      have hcu : Commute a u.prod :=
        Commute.list_prod_right u a fun γ hγ ↦ by
          by_cases hαγ : a = γ
          · exact hαγ ▸ rfl
          · exact hcomm haΔ (huΔ γ hγ) hαγ
      rw [List.prod_cons, hprod, List.countP_cons, decide_eq_true rfl,
        ite_eq_left rfl, pow_succ', ← mul_assoc, hcu.eq, mul_assoc]
    · refine ⟨a :: u, fun γ hγ ↦ (List.mem_cons.mp hγ).elim (· ▸ haΔ) (huΔ γ), ?_⟩
      rw [List.prod_cons, hprod, List.prod_cons, mul_assoc, List.countP_cons,
        decide_eq_false haδ, ite_eq_right Bool.false_ne_true, add_zero]

private lemma list_length_eq_sum_countP {α : Type*} [DecidableEq α] (Δ : Finset α)
    (w : List α) (hw : ∀ x ∈ w, x ∈ Δ) :
    w.length = ∑ x ∈ Δ, w.countP (fun γ ↦ decide (γ = x)) := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    have haΔ : a ∈ Δ := hw a List.mem_cons_self
    rw [List.length_cons, ih (fun γ hγ ↦ hw γ (List.mem_cons_of_mem a hγ))]
    have hstep : ∑ x ∈ Δ, (a :: ws).countP (fun γ ↦ decide (γ = x)) =
        ∑ x ∈ Δ, (ws.countP (fun γ ↦ decide (γ = x)) + if a = x then 1 else 0) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [List.countP_cons]
        by_cases hax : a = x <;> simp [hax]
    rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left haΔ]

/-- For a finite set $\Delta \subseteq \mathrm{End}_A(M)$ of pairwise commuting $A$-endomorphisms,
$M$ is $\Delta$-locally nilpotent iff each $\delta \in \Delta$ is locally nilpotent. -/
theorem isLocNilpotentModule_iff_forall_isLocNilpotentEnd_of_finite
    {Δ : Set (Module.End A M)} (hfin : Δ.Finite) (hcomm : Δ.Pairwise Commute) :
    IsLocNilpotentModule Δ ↔ ∀ δ ∈ Δ, IsLocNilpotentEnd δ := by
  classical
  refine ⟨fun hM δ hδ ↦ hM.isLocNilpotentEnd hδ, fun hall ↦ ?_⟩
  rw [isLocNilpotentModule_iff]
  intro m
  choose f hf using fun δ (hδ : δ ∈ hfin.toFinset) ↦
    isLocNilpotentEnd_iff_exists_pow.mp (hall δ (hfin.mem_toFinset.mp hδ)) m
  refine ⟨∑ δ ∈ hfin.toFinset.attach, f δ.1 δ.2, fun T hT ↦ ?_⟩
  obtain ⟨w, hlen, hw, rfl⟩ := mem_endSetPow_iff.mp hT
  have hw_fin : ∀ δ ∈ w, δ ∈ hfin.toFinset := fun δ hδ ↦ hfin.mem_toFinset.mpr (hw δ hδ)
  have hsum_count :
      w.length =
        ∑ δ ∈ hfin.toFinset.attach, w.countP (fun γ ↦ decide (γ = δ.1)) := by
    rw [list_length_eq_sum_countP hfin.toFinset w hw_fin]
    exact (Finset.sum_attach hfin.toFinset (fun δ ↦ w.countP (fun γ ↦ decide (γ = δ)))).symm
  have hex : ∃ δ : {x // x ∈ hfin.toFinset},
      f δ.1 δ.2 ≤ w.countP (fun γ ↦ decide (γ = δ.1)) := by
    by_contra! hlt
    have hle := Finset.sum_le_sum (s := hfin.toFinset.attach)
      (fun δ _ ↦ Nat.le_of_lt (hlt δ))
    omega
  obtain ⟨⟨δ₀, hδ₀_fin⟩, hcount⟩ := hex
  obtain ⟨u, -, hprod⟩ := factor_pow_count_of_commute hcomm δ₀ w hw
  rw [hprod, mul_apply_eq_comp,
    Module.End.pow_map_zero_of_le hcount (hf δ₀ hδ₀_fin), map_zero]

end LocNilpotentModuleFinite

/-! ### 2. Noncommutative $A$-derivations and $\Delta$-locally nilpotent algebras -/

section LocNilpotentAlgebra

variable {K E : Type*} [CommRing K] [Ring E] [Algebra K E]

/-- A $K$-linear endomorphism $\delta \in \mathrm{End}_K(E)$ is a relative $A$-derivation
(`IsRelDerivation A δ`) if it satisfies the Leibniz rule and is left $A$-linear. -/
@[expose] def IsRelDerivation (A : Subalgebra K E) (δ : Module.End K E) : Prop :=
  (∀ x y : E, δ (x * y) = δ x * y + x * δ y) ∧ ∀ a ∈ A, ∀ e : E, δ (a * e) = a * δ e

/-- Definitional unfolding of `IsRelDerivation`. -/
lemma isRelDerivation_def (A : Subalgebra K E) (δ : Module.End K E) :
    IsRelDerivation A δ =
      ((∀ x y : E, δ (x * y) = δ x * y + x * δ y) ∧
        ∀ a ∈ A, ∀ e : E, δ (a * e) = a * δ e) := rfl

/-- Characterization of `IsRelDerivation`. -/
@[simp, grind =]
theorem isRelDerivation_iff {A : Subalgebra K E} {δ : Module.End K E} :
    IsRelDerivation A δ ↔
      (∀ x y : E, δ (x * y) = δ x * y + x * δ y) ∧ ∀ a ∈ A, ∀ e : E, δ (a * e) = a * δ e :=
  Iff.rfl

/-- A relative $A$-derivation belongs to `TauCeti.derivationLieAlgebra K E`. -/
theorem IsRelDerivation.mem_derivationLieAlgebra {A : Subalgebra K E} {δ : Module.End K E}
    (hδ : IsRelDerivation A δ) : δ ∈ TauCeti.derivationLieAlgebra K E :=
  TauCeti.mem_derivationLieAlgebra.mpr hδ.1

/-- A relative $A$-derivation vanishes on $1$. -/
theorem IsRelDerivation.apply_one {A : Subalgebra K E} {δ : Module.End K E}
    (hδ : IsRelDerivation A δ) : δ 1 = 0 := by
  have h1 : δ (1 * 1) = δ 1 * 1 + 1 * δ 1 := hδ.1 1 1
  simp only [one_mul, mul_one] at h1
  exact left_eq_add.mp h1

/-- A relative $A$-derivation vanishes on $A$. -/
theorem IsRelDerivation.apply_eq_zero {A : Subalgebra K E} {δ : Module.End K E}
    (hδ : IsRelDerivation A δ) {a : E} (ha : a ∈ A) : δ a = 0 := by
  rw [← mul_one a, hδ.2 a ha 1, hδ.apply_one, mul_zero]

/-- A relative $A$-derivation is right $A$-linear. -/
theorem IsRelDerivation.map_mul_right {A : Subalgebra K E} {δ : Module.End K E}
    (hδ : IsRelDerivation A δ) {a : E} (ha : a ∈ A) (e : E) : δ (e * a) = δ e * a := by
  rw [hδ.1 e a, hδ.apply_eq_zero ha, mul_zero, add_zero]

/-- Characterization of `IsRelDerivation A δ` as a derivation vanishing on $A$. -/
theorem isRelDerivation_iff_leibniz_and_apply_eq_zero {A : Subalgebra K E} {δ : Module.End K E} :
    IsRelDerivation A δ ↔
      (∀ x y : E, δ (x * y) = δ x * y + x * δ y) ∧ ∀ a ∈ A, δ a = 0 :=
  ⟨fun h ↦ ⟨h.1, fun _ ha ↦ h.apply_eq_zero ha⟩,
    fun ⟨hl, hz⟩ ↦ ⟨hl, fun a ha e ↦ by rw [hl a e, hz a ha, zero_mul, zero_add]⟩⟩

/-- Antidiagonal form of the iterated Leibniz rule for an algebra derivation. -/
theorem derivation_pow_mul_antidiagonal {δ : Module.End K E}
    (hδ : ∀ x y : E, δ (x * y) = δ x * y + x * δ y) (n : ℕ) (a b : E) :
    (δ ^ n) (a * b) =
      ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1) • ((δ ^ ij.1) a * (δ ^ ij.2) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j ↦ (δ ^ i) a * (δ ^ j) b) n]
    simp only [pow_succ', mul_apply_eq_comp, ih, map_sum, map_nsmul, hδ,
      nsmul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun ij hij ↦ by
      rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hij).symm]

/-- Iterated Leibniz binomial identity
$\delta^n(a b) = \sum_{i=0}^n \binom{n}{i} \delta^i(a) \delta^{n-i}(b)$. -/
theorem derivation_pow_mul {δ : Module.End K E}
    (hδ : ∀ x y : E, δ (x * y) = δ x * y + x * δ y) (n : ℕ) (a b : E) :
    (δ ^ n) (a * b) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i) • ((δ ^ i) a * (δ ^ (n - i)) b) := by
  rw [derivation_pow_mul_antidiagonal hδ n a b, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i) • ((δ ^ i) a * (δ ^ j) b)) n]

private lemma word_prod_mul_mem_addSubgroup_closure {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y)
    (w : List (Module.End K E)) (hw : ∀ δ ∈ w, δ ∈ Δ) (a b : E) :
    w.prod (a * b) ∈
      AddSubgroup.closure
        {z : E | ∃ u v : List (Module.End K E), (∀ δ ∈ u, δ ∈ Δ) ∧ (∀ δ ∈ v, δ ∈ Δ) ∧
          u.length + v.length = w.length ∧ z = u.prod a * v.prod b} := by
  induction w generalizing a b with
  | nil => exact AddSubgroup.subset_closure ⟨[], [], by simp, by simp, rfl, by simp⟩
  | cons δ ws ih =>
    have hδ : δ ∈ Δ := hw δ List.mem_cons_self
    have hrec := ih (fun γ hγ ↦ hw γ (List.mem_cons_of_mem δ hγ)) a b
    let S₁ := AddSubgroup.closure
      {z : E | ∃ u v : List (Module.End K E), (∀ γ ∈ u, γ ∈ Δ) ∧ (∀ γ ∈ v, γ ∈ Δ) ∧
        u.length + v.length = ws.length ∧ z = u.prod a * v.prod b}
    let S₂ := AddSubgroup.closure
      {z : E | ∃ u v : List (Module.End K E), (∀ γ ∈ u, γ ∈ Δ) ∧ (∀ γ ∈ v, γ ∈ Δ) ∧
        u.length + v.length = (δ :: ws).length ∧ z = u.prod a * v.prod b}
    have hmap : ∀ z ∈ S₁, δ z ∈ S₂ := fun z hz ↦ by
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨u, v, hu, hv, hlen, rfl⟩ := hz
        rw [hΔ δ hδ (u.prod a) (v.prod b)]
        exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨δ :: u, v,
          fun γ hγ ↦ (List.mem_cons.mp hγ).elim (· ▸ hδ) (hu γ), hv,
          by simp only [List.length_cons] at hlen ⊢; omega, by simp⟩)
          (AddSubgroup.subset_closure ⟨u, δ :: v, hu,
            fun γ hγ ↦ (List.mem_cons.mp hγ).elim (· ▸ hδ) (hv γ),
            by simp only [List.length_cons] at hlen ⊢; omega, by simp⟩)
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
      | neg _ _ hx => rw [map_neg]; exact AddSubgroup.neg_mem _ hx
    rw [List.prod_cons, mul_apply_eq_comp]
    exact hmap _ hrec

/-- The subalgebra of $\Delta$-constants $E^\Delta = \bigcap_{\delta \in \Delta} \ker_E(\delta)$.
-/
@[expose] def algConstants (Δ : Set (Module.End K E))
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y) : Subalgebra K E where
  carrier := {e : E | ∀ δ ∈ Δ, δ e = 0}
  mul_mem' := by
    intro a b ha hb δ hδ
    rw [hΔ δ hδ a b, ha δ hδ, hb δ hδ, zero_mul, mul_zero, add_zero]
  one_mem' := by
    intro δ hδ
    have h1 : δ (1 * 1) = δ 1 * 1 + 1 * δ 1 := hΔ δ hδ 1 1
    simp only [one_mul, mul_one] at h1; exact left_eq_add.mp h1
  add_mem' := by intro a b ha hb δ hδ; rw [map_add, ha δ hδ, hb δ hδ, add_zero]
  zero_mem' := by intro δ _; exact map_zero δ
  algebraMap_mem' := by
    intro r δ hδ
    have h1 : δ (1 * 1) = δ 1 * 1 + 1 * δ 1 := hΔ δ hδ 1 1
    simp only [one_mul, mul_one] at h1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, left_eq_add.mp h1, smul_zero]

/-- Membership characterization for `algConstants`. -/
@[simp, grind =]
theorem mem_algConstants_iff {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y} {e : E} :
    e ∈ algConstants Δ hΔ ↔ ∀ δ ∈ Δ, δ e = 0 := Iff.rfl

/-- If $\Delta \subseteq \mathrm{Der}_A(E)$, then $A \le E^\Delta$. -/
theorem le_algConstants_of_isRelDerivation {A : Subalgebra K E} {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, IsRelDerivation A δ) :
    A ≤ algConstants Δ (fun δ hδ ↦ (isRelDerivation_iff.mp (hΔ δ hδ)).1) :=
  fun _ ha δ hδ ↦ (hΔ δ hδ).apply_eq_zero ha

/-- The $i$-th step $N_\Delta(E)_i = \mathrm{ann}_E(\Delta^{i+1})$ as a $K$-submodule of $E$. -/
@[expose] def locNilpotentAlgFiltration (Δ : Set (Module.End K E)) (i : ℕ) : Submodule K E :=
  locNilpotentSubmoduleFiltration (A := K) Δ i

/-- Definitional unfolding of `locNilpotentAlgFiltration`. -/
lemma locNilpotentAlgFiltration_def (Δ : Set (Module.End K E)) (i : ℕ) :
    locNilpotentAlgFiltration (K := K) Δ i = locNilpotentSubmoduleFiltration (A := K) Δ i := rfl

/-- Membership characterization for `locNilpotentAlgFiltration`. -/
@[simp, grind =]
theorem mem_locNilpotentAlgFiltration_iff {Δ : Set (Module.End K E)} {i : ℕ} {e : E} :
    e ∈ locNilpotentAlgFiltration (K := K) Δ i ↔ ∀ T ∈ endSetPow Δ (i + 1), T e = 0 := Iff.rfl

/-- Zero-step characterization for `locNilpotentAlgFiltration`. -/
theorem mem_locNilpotentAlgFiltration_zero_iff {Δ : Set (Module.End K E)} {e : E} :
    e ∈ locNilpotentAlgFiltration (K := K) Δ 0 ↔ ∀ δ ∈ Δ, δ e = 0 :=
  mem_locNilpotentSubmoduleFiltration_zero_iff

/-- Successor-step characterization for `locNilpotentAlgFiltration`. -/
theorem mem_locNilpotentAlgFiltration_succ_iff {Δ : Set (Module.End K E)} {i : ℕ} {e : E} :
    e ∈ locNilpotentAlgFiltration (K := K) Δ (i + 1) ↔
      ∀ δ ∈ Δ, δ e ∈ locNilpotentAlgFiltration (K := K) Δ i :=
  mem_locNilpotentSubmoduleFiltration_succ_iff

/-- Monotonicity of `locNilpotentAlgFiltration`. -/
theorem locNilpotentAlgFiltration_mono (Δ : Set (Module.End K E)) :
    Monotone (locNilpotentAlgFiltration (K := K) Δ) :=
  locNilpotentSubmoduleFiltration_mono (A := K) Δ

/-- Applying any $\delta \in \Delta$ maps $N_\Delta(E)_{i+1}$ into $N_\Delta(E)_i$. -/
theorem apply_mem_locNilpotentAlgFiltration_of_succ {Δ : Set (Module.End K E)} {i : ℕ} {e : E}
    (he : e ∈ locNilpotentAlgFiltration (K := K) Δ (i + 1)) {δ : Module.End K E} (hδ : δ ∈ Δ) :
    δ e ∈ locNilpotentAlgFiltration (K := K) Δ i :=
  apply_mem_locNilpotentSubmoduleFiltration_of_succ he hδ

/-- Every $\delta \in \Delta$ annihilates $N_\Delta(E)_0$. -/
theorem apply_eq_zero_of_mem_locNilpotentAlgFiltration_zero {Δ : Set (Module.End K E)} {e : E}
    (he : e ∈ locNilpotentAlgFiltration (K := K) Δ 0) {δ : Module.End K E} (hδ : δ ∈ Δ) :
    δ e = 0 :=
  apply_eq_zero_of_mem_locNilpotentSubmoduleFiltration_zero he hδ

/-- Multiplicative filtration compatibility $N_\Delta(E)_i N_\Delta(E)_j \subseteq
N_\Delta(E)_{i+j}$. -/
theorem mul_mem_locNilpotentAlgFiltration {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y) {i j : ℕ} {a b : E}
    (ha : a ∈ locNilpotentAlgFiltration (K := K) Δ i)
    (hb : b ∈ locNilpotentAlgFiltration (K := K) Δ j) :
    a * b ∈ locNilpotentAlgFiltration (K := K) Δ (i + j) := by
  intro T hT
  obtain ⟨w, hlen, hw, rfl⟩ := mem_endSetPow_iff.mp hT
  have hmem := word_prod_mul_mem_addSubgroup_closure hΔ w hw a b
  generalize hw_eq : w.prod (a * b) = target at hmem ⊢
  clear hw_eq
  induction hmem using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
    rcases show i + 1 ≤ u.length ∨ j + 1 ≤ v.length by omega with hu_ge | hv_ge
    · have hua := locNilpotentAlgFiltration_mono Δ (show i ≤ u.length - 1 by omega) ha u.prod
        (by rw [show u.length - 1 + 1 = u.length by omega]
            exact mem_endSetPow_iff.mpr ⟨u, rfl, hu, rfl⟩)
      rw [hua, zero_mul]
    · have hvb := locNilpotentAlgFiltration_mono Δ (show j ≤ v.length - 1 by omega) hb v.prod
        (by rw [show v.length - 1 + 1 = v.length by omega]
            exact mem_endSetPow_iff.mpr ⟨v, rfl, hv, rfl⟩)
      rw [hvb, mul_zero]
  | zero => rfl
  | add _ _ _ _ hx hy => rw [hx, hy, add_zero]
  | neg _ _ hx => rw [hx, neg_zero]

/-- The $\Delta$-locally nilpotent subalgebra $N_\Delta(E) = \bigcup_{i \ge 0} N_\Delta(E)_i$ as a
`Subalgebra K E`. -/
@[expose] def locNilpotentAlg (Δ : Set (Module.End K E))
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y) : Subalgebra K E where
  carrier := (locNilpotentSubmodule (A := K) Δ : Set E)
  zero_mem' := (locNilpotentSubmodule (A := K) Δ).zero_mem
  add_mem' ha hb := (locNilpotentSubmodule (A := K) Δ).add_mem ha hb
  one_mem' := mem_locNilpotentSubmodule_iff.mpr
    ⟨0, mem_locNilpotentAlgFiltration_zero_iff.mpr fun δ hδ ↦ (algConstants Δ hΔ).one_mem' δ hδ⟩
  mul_mem' ha hb := by
    obtain ⟨i, hi⟩ := mem_locNilpotentSubmodule_iff.mp ha
    obtain ⟨j, hj⟩ := mem_locNilpotentSubmodule_iff.mp hb
    exact mem_locNilpotentSubmodule_iff.mpr ⟨i + j, mul_mem_locNilpotentAlgFiltration hΔ hi hj⟩
  algebraMap_mem' r := mem_locNilpotentSubmodule_iff.mpr
    ⟨0, mem_locNilpotentAlgFiltration_zero_iff.mpr fun δ hδ ↦
      (algConstants Δ hΔ).algebraMap_mem' r δ hδ⟩

/-- Definitional unfolding of `locNilpotentAlg`. -/
lemma locNilpotentAlg_def (Δ : Set (Module.End K E))
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y) :
    (locNilpotentAlg Δ hΔ).toSubmodule = locNilpotentSubmodule (A := K) Δ :=
  SetLike.coe_injective rfl

/-- Membership characterization for `locNilpotentAlg`. -/
@[simp, grind =]
theorem mem_locNilpotentAlg_iff {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y} {e : E} :
    e ∈ locNilpotentAlg Δ hΔ ↔ ∃ i : ℕ, e ∈ locNilpotentAlgFiltration (K := K) Δ i := by
  change e ∈ locNilpotentSubmodule (A := K) Δ ↔ _
  exact mem_locNilpotentSubmodule_iff

/-- Identification of the zero-order step $N_\Delta(E)_0$ with the constant subalgebra $E^\Delta$.
-/
theorem locNilpotentAlgFiltration_zero_eq_algConstants (Δ : Set (Module.End K E))
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y) :
    locNilpotentAlgFiltration (K := K) Δ 0 = (algConstants Δ hΔ).toSubmodule := by
  ext e
  change e ∈ locNilpotentAlgFiltration (K := K) Δ 0 ↔ e ∈ algConstants Δ hΔ
  rw [mem_locNilpotentAlgFiltration_zero_iff, mem_algConstants_iff]

/-- If $\Delta \subseteq \mathrm{Der}_A(E)$, then $A \le N_\Delta(E)_0$. -/
theorem subalgebra_le_locNilpotentAlgFiltration_zero {A : Subalgebra K E}
    {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, IsRelDerivation A δ) :
    A.toSubmodule ≤ locNilpotentAlgFiltration (K := K) Δ 0 := by
  rw [locNilpotentAlgFiltration_zero_eq_algConstants Δ
    (fun δ hδ ↦ (isRelDerivation_iff.mp (hΔ δ hδ)).1)]
  exact le_algConstants_of_isRelDerivation hΔ

/-- Each step $N_\Delta(E)_i$ is closed under left and right multiplication by $A$. -/
theorem mul_mem_locNilpotentAlgFiltration_of_mem_subalgebra {A : Subalgebra K E}
    {Δ : Set (Module.End K E)} (hΔ : ∀ δ ∈ Δ, IsRelDerivation A δ) {i : ℕ}
    {a e : E} (ha : a ∈ A) (he : e ∈ locNilpotentAlgFiltration (K := K) Δ i) :
    a * e ∈ locNilpotentAlgFiltration (K := K) Δ i ∧
      e * a ∈ locNilpotentAlgFiltration (K := K) Δ i :=
  have ha0 := subalgebra_le_locNilpotentAlgFiltration_zero hΔ ha
  ⟨by simpa only [zero_add] using mul_mem_locNilpotentAlgFiltration (fun δ hδ ↦ (hΔ δ hδ).1) ha0 he,
   by simpa only [add_zero] using mul_mem_locNilpotentAlgFiltration (fun δ hδ ↦ (hΔ δ hδ).1) he ha0⟩

/-- $A \le N_\Delta(E)$ when $\Delta \subseteq \mathrm{Der}_A(E)$. -/
theorem subalgebra_le_locNilpotentAlg {A : Subalgebra K E} {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, IsRelDerivation A δ) :
    A ≤ locNilpotentAlg Δ (fun δ hδ ↦ (isRelDerivation_iff.mp (hΔ δ hδ)).1) := fun _ ha ↦
  mem_locNilpotentAlg_iff.mpr ⟨0, subalgebra_le_locNilpotentAlgFiltration_zero hΔ ha⟩

/-- The $\Delta$-order filtration inside $N_\Delta(E)$. -/
@[expose] def locNilpotentSubalgFiltration (Δ : Set (Module.End K E))
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y) (i : ℕ) :
    Submodule K (locNilpotentAlg Δ hΔ) :=
  (locNilpotentAlgFiltration (K := K) Δ i).comap (locNilpotentAlg Δ hΔ).val.toLinearMap

/-- Membership in `locNilpotentSubalgFiltration`. -/
@[simp, grind =]
theorem mem_locNilpotentSubalgFiltration_iff {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y} {i : ℕ}
    {e : locNilpotentAlg Δ hΔ} :
    e ∈ locNilpotentSubalgFiltration Δ hΔ i ↔
      (e : E) ∈ locNilpotentAlgFiltration (K := K) Δ i := Iff.rfl

/-- $N_\Delta(E)_0 = E^\Delta$ as a subalgebra of $N_\Delta(E)$. -/
@[expose] def locNilpotentAlgZeroSubalgebra (Δ : Set (Module.End K E))
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y) :
    Subalgebra K (locNilpotentAlg Δ hΔ) :=
  (algConstants Δ hΔ).comap (locNilpotentAlg Δ hΔ).val

/-- Membership in `locNilpotentAlgZeroSubalgebra`. -/
@[simp, grind =]
theorem mem_locNilpotentAlgZeroSubalgebra_iff {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y}
    {e : locNilpotentAlg Δ hΔ} :
    e ∈ locNilpotentAlgZeroSubalgebra Δ hΔ ↔
      (e : E) ∈ locNilpotentAlgFiltration (K := K) Δ 0 := by
  change (e : E) ∈ algConstants Δ hΔ ↔ _
  rw [← Subalgebra.mem_toSubmodule, ← locNilpotentAlgFiltration_zero_eq_algConstants Δ hΔ]

/-- Restriction of $\delta \in \Delta$ to a $K$-linear endomorphism of $N_\Delta(E)$. -/
@[expose] def restrictDerToLocNilpotentAlg {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y)
    (δ : Module.End K E) (hδ : δ ∈ Δ) : Module.End K (locNilpotentAlg Δ hΔ) where
  toFun x := ⟨δ (x : E), by
    obtain ⟨i, hi⟩ := mem_locNilpotentAlg_iff.mp x.2
    rcases i with _ | i
    · exact mem_locNilpotentAlg_iff.mpr
        ⟨0, by rw [apply_eq_zero_of_mem_locNilpotentAlgFiltration_zero hi hδ]; exact zero_mem _⟩
    · exact mem_locNilpotentAlg_iff.mpr ⟨i, apply_mem_locNilpotentAlgFiltration_of_succ hi hδ⟩⟩
  map_add' x y := Subtype.ext (map_add δ (x : E) (y : E))
  map_smul' k x := Subtype.ext (map_smul δ k (x : E))

/-- Coercion of `restrictDerToLocNilpotentAlg`. -/
@[simp]
theorem coe_restrictDerToLocNilpotentAlg_apply {Δ : Set (Module.End K E)}
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y)
    {δ : Module.End K E} (hδ : δ ∈ Δ) (x : locNilpotentAlg Δ hΔ) :
    (restrictDerToLocNilpotentAlg hΔ δ hδ x : E) = δ (x : E) := rfl

/-- The order function $\mathrm{ord}(a)$ on $N_\Delta(E)$. -/
noncomputable def locNilpotentOrd (Δ : Set (Module.End K E)) (a : E) : ℕ :=
  sInf {i : ℕ | a ∈ locNilpotentAlgFiltration (K := K) Δ i}

/-- For $a \in N_\Delta(E)$, $a \in N_\Delta(E)_{\mathrm{ord}(a)}$. -/
theorem mem_locNilpotentAlgFiltration_locNilpotentOrd {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y} {a : E}
    (ha : a ∈ locNilpotentAlg Δ hΔ) :
    a ∈ locNilpotentAlgFiltration (K := K) Δ (locNilpotentOrd (K := K) Δ a) :=
  Nat.sInf_mem (show {i : ℕ | a ∈ locNilpotentAlgFiltration (K := K) Δ i}.Nonempty from
    mem_locNilpotentAlg_iff.mp ha)

/-- Characterization `locNilpotentOrd Δ a ≤ i ↔ a ∈ N_Δ(E)_i`. -/
theorem locNilpotentOrd_le_iff {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y} {a : E}
    (ha : a ∈ locNilpotentAlg Δ hΔ) {i : ℕ} :
    locNilpotentOrd (K := K) Δ a ≤ i ↔ a ∈ locNilpotentAlgFiltration (K := K) Δ i :=
  ⟨fun h ↦ locNilpotentAlgFiltration_mono Δ h
    (mem_locNilpotentAlgFiltration_locNilpotentOrd ha), fun h ↦ Nat.sInf_le h⟩

/-- $\mathrm{ord}(a) = 0 \iff a \in N_\Delta(E)_0$ for $a \in N_\Delta(E)$. -/
theorem locNilpotentOrd_eq_zero_iff {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y} {a : E}
    (ha : a ∈ locNilpotentAlg Δ hΔ) :
    locNilpotentOrd (K := K) Δ a = 0 ↔ a ∈ locNilpotentAlgFiltration (K := K) Δ 0 := by
  rw [← Nat.le_zero, locNilpotentOrd_le_iff ha]

/-- For $i \ge 0$, $\mathrm{ord}(a) = i + 1 \iff a \in N_\Delta(E)_{i+1} \setminus N_\Delta(E)_i$.
-/
theorem locNilpotentOrd_eq_succ_iff {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y} {a : E}
    (ha : a ∈ locNilpotentAlg Δ hΔ) {i : ℕ} :
    locNilpotentOrd (K := K) Δ a = i + 1 ↔
      a ∈ locNilpotentAlgFiltration (K := K) Δ (i + 1) ∧
        a ∉ locNilpotentAlgFiltration (K := K) Δ i := by
  rw [show locNilpotentOrd (K := K) Δ a = i + 1 ↔
      locNilpotentOrd (K := K) Δ a ≤ i + 1 ∧ ¬ locNilpotentOrd (K := K) Δ a ≤ i by omega,
    locNilpotentOrd_le_iff ha, locNilpotentOrd_le_iff ha]

/-- Subadditivity of order: $\mathrm{ord}(a b) \le \mathrm{ord}(a) + \mathrm{ord}(b)$. -/
theorem locNilpotentOrd_mul_le {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y} {a b : E}
    (ha : a ∈ locNilpotentAlg Δ hΔ) (hb : b ∈ locNilpotentAlg Δ hΔ) :
    locNilpotentOrd (K := K) Δ (a * b) ≤
      locNilpotentOrd (K := K) Δ a + locNilpotentOrd (K := K) Δ b :=
  Nat.sInf_le (mul_mem_locNilpotentAlgFiltration hΔ
    (mem_locNilpotentAlgFiltration_locNilpotentOrd ha)
    (mem_locNilpotentAlgFiltration_locNilpotentOrd hb))

/-- The inner derivation $\mathrm{ad}_a : E \to E$, $f \mapsto a f - f a$. -/
@[expose] def innerDer (a : E) : Module.End K E where
  toFun f := a * f - f * a
  map_add' f g := by simp only [mul_add, add_mul]; abel
  map_smul' k f := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Evaluation of `innerDer`. -/
@[simp, grind =]
theorem innerDer_apply (a f : E) : innerDer (K := K) a f = a * f - f * a := rfl

/-- Leibniz rule for `innerDer a`. -/
theorem innerDer_leibniz (a x y : E) :
    innerDer (K := K) a (x * y) = innerDer (K := K) a x * y + x * innerDer (K := K) a y := by
  simp only [innerDer_apply, mul_sub, sub_mul, mul_assoc]; abel

/-- `innerDer a` belongs to `TauCeti.derivationLieAlgebra K E`. -/
theorem innerDer_mem_derivationLieAlgebra (a : E) :
    innerDer (K := K) a ∈ TauCeti.derivationLieAlgebra K E :=
  TauCeti.mem_derivationLieAlgebra.mpr (innerDer_leibniz a)

/-- If `a` commutes with $A$, then `innerDer a` is a relative $A$-derivation. -/
theorem isRelDerivation_innerDer_of_commute {A : Subalgebra K E} {a : E}
    (ha : ∀ x ∈ A, Commute a x) : IsRelDerivation A (innerDer (K := K) a) :=
  isRelDerivation_iff_leibniz_and_apply_eq_zero.mpr
    ⟨innerDer_leibniz a, fun x hx ↦ sub_eq_zero.mpr (ha x hx).eq⟩

end LocNilpotentAlgebra

end Papers.arxiv_2406_07569
