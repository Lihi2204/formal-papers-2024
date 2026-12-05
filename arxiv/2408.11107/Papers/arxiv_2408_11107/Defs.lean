module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim L. Alderson, "Bounds on MLDR Codes Over
   ℤ pt", arXiv:2408.11107, https://arxiv.org/abs/2408.11107, DOI:
   https://doi.org/10.1109/tit.2025.3579249. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LeeMetric.Basic
public import PaperLib.InformationTheory.Coding.MDSBounds.Ball
public import PaperLib.InformationTheory.Coding.PrimePowerCodes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries and Core Definitions for MLDR Codes Over $\mathbb{Z}_{p^t}$

This module formalizes Sections 2.1–2.3 (and Remark 1 of Section 2.4) of Tim L. Alderson,
*"Bounds on MLDR Codes Over $\mathbb{Z}_{p^t}$"* (`arXiv:2408.11107v3`, `MLDR_Codes_v2.tex`
lines 92–234), under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib`
coding-theory carriers:

* **Section 2.1 (`IsAsMDS`, `IsAMDS`, `maxMDSLength`)**: $\mathrm{A}^s\mathrm{MDS}$ and AMDS linear
  codes via `InformationTheory.Coding.singletonDefect`, maximum MDS block length $m(k, q)$, Bush's
  identity $m(k, q) = k + 1$ for $k \ge q$, Ball's bound $m(k, p) \le p + 1$ for $2 \le k \le p$,
  and the Singleton-defect length inequalities
  (`\label{eqn: linear code length bounded by defect}`).
* **Section 2.2 (`ptType`, `HasIntegralPtType`, `freeRank`, `IsFreeLinearCode`,
  `singleton_bound_prime_pow`)**: the $p^t$-type $\kappa(\mathcal{C}) = \log_{p^t}(|\mathcal{C}|)$
  (`\label{eqn: kappa}`), integral $p^t$-type codes, free rank $k_1$ and Ulm primary decomposition
  (`\label{eqn: C isomsm}`), Remark 1 (`\label{rem: kappa at least $K/t$}`), and the rank Singleton
  bound (`\label{lem: Singleton MDR}`).
* **Section 2.3 (`zmodPowOneWordEquiv`, `mldrMaxLeeMinDist_one_eq_sSup_finrank`)**: prime-field
  bridges between `ZMod (p ^ 1)` and `ZMod p` for Lee weights, minimum Lee distance,
  `AddCommGroup.pRank`, and the extremal MLDR parameter $\Phi(n, K, p^t)$ (`\label{phi for MLD}`).

## Main declarations

* `Papers.«arxiv-2408.11107».IsAsMDS`, `Papers.«arxiv-2408.11107».IsAMDS`,
  `Papers.«arxiv-2408.11107».maxMDSLength`,
  `Papers.«arxiv-2408.11107».maxMDSLength_eq_add_one_of_card_le`,
  `Papers.«arxiv-2408.11107».singletonDefect_length_bounds`.
* `Papers.«arxiv-2408.11107».ptType`, `Papers.«arxiv-2408.11107».HasIntegralPtType`,
  `Papers.«arxiv-2408.11107».freeRank`, `Papers.«arxiv-2408.11107».IsFreeLinearCode`,
  `Papers.«arxiv-2408.11107».ptType_bounds_of_pRank`,
  `Papers.«arxiv-2408.11107».singleton_bound_prime_pow`.
* `Papers.«arxiv-2408.11107».mldrMaxLeeMinDist_one_eq_sSup_finrank`,
  `Papers.«arxiv-2408.11107».leeMinDist_le_mldrMaxLeeMinDist_one`,
  `Papers.«arxiv-2408.11107».exists_linearCode_prime_leeMinDist_eq`.

## Source correspondence

* `MLDR_Codes_v2.tex`:
  Section 2.1 (`\label{sec: MDS Codes and Singleton}`,
  Eq. `\label{eqn: linear code length bounded by defect}`),
  Section 2.2 (Eq. `\label{eqn: kappa}`, Eq. `\label{eqn: C isomsm}`,
  Lemma `\label{lem: Singleton MDR}`),
  Section 2.3 (`\label{subsec: Lee Weight}`, Eq. `\label{phi for MLD}`),
  Section 2.4 Remark `\label{rem: kappa at least $K/t$}`.
-/

public section

namespace Papers.arxiv_2408_11107

open TauCeti InformationTheory.Coding

/-! ### 1. Section 2.1: MDS Codes, $\mathrm{A}^s\mathrm{MDS}$ Codes, and Singleton Defect -/

section Section21

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- A nonzero linear code `C ≤ ι → F` is an **$\mathrm{A}^s\mathrm{MDS}$ code** if its Singleton
defect equals `s`: `Fintype.card ι - Module.finrank F C + 1 - hammingMinDist C = s`. -/
def IsAsMDS (s : ℕ) (C : LinearCode F ι) : Prop :=
  C ≠ ⊥ ∧ singletonDefect C = s

/-- Definitional unfolding of `IsAsMDS`. -/
theorem isAsMDS_def (s : ℕ) (C : LinearCode F ι) :
    IsAsMDS s C ↔ C ≠ ⊥ ∧ singletonDefect C = s := by rfl

/-- Characterization of `IsAsMDS s C` for a nonzero linear code. -/
@[simp]
theorem isAsMDS_iff_of_ne_bot {s : ℕ} {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsAsMDS s C ↔ singletonDefect C = s := by
  rw [isAsMDS_def]
  exact and_iff_right hC

/-- The zero code is never $\mathrm{A}^s\mathrm{MDS}$. -/
@[simp]
theorem not_isAsMDS_bot (s : ℕ) : ¬ IsAsMDS s (⊥ : LinearCode F ι) := by
  rw [isAsMDS_def]
  exact fun h ↦ h.1 rfl

/-- Every $\mathrm{A}^s\mathrm{MDS}$ code is nonzero. -/
theorem IsAsMDS.ne_bot {s : ℕ} {C : LinearCode F ι} (h : IsAsMDS s C) : C ≠ ⊥ :=
  (isAsMDS_def s C).mp h |>.1

/-- Singleton defect of an $\mathrm{A}^s\mathrm{MDS}$ code equals `s`. -/
theorem IsAsMDS.singletonDefect_eq {s : ℕ} {C : LinearCode F ι} (h : IsAsMDS s C) :
    singletonDefect C = s :=
  (isAsMDS_def s C).mp h |>.2

/-- An $\mathrm{A}^0\mathrm{MDS}$ code is precisely an MDS code. -/
@[simp]
theorem isAsMDS_zero_iff_isMDS {C : LinearCode F ι} : IsAsMDS 0 C ↔ IsMDS C := by
  by_cases hC : C = ⊥
  · subst hC; simp
  · rw [isAsMDS_iff_of_ne_bot hC, singletonDefect_eq_zero_iff hC]

/-- Exact Singleton-defect relation for an $\mathrm{A}^s\mathrm{MDS}$ code:
`Module.finrank F C + hammingMinDist C + s = Fintype.card ι + 1`. -/
theorem IsAsMDS.finrank_add_hammingMinDist_add_eq {s : ℕ} {C : LinearCode F ι}
    (h : IsAsMDS s C) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist + s = Fintype.card ι + 1 := by
  rw [← h.singletonDefect_eq]
  exact finrank_add_hammingMinDist_add_singletonDefect_eq h.ne_bot

/-- Exact minimum Hamming distance of an $\mathrm{A}^s\mathrm{MDS}$ code:
`hammingMinDist C = Fintype.card ι - Module.finrank F C + 1 - s`. -/
theorem IsAsMDS.hammingMinDist_eq {s : ℕ} {C : LinearCode F ι} (h : IsAsMDS s C) :
    (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C + 1 - s := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hsum := h.finrank_add_hammingMinDist_add_eq
  omega

/-- A nonzero linear code is **Almost-MDS (AMDS)** if its Singleton defect is `1`. -/
def IsAMDS (C : LinearCode F ι) : Prop := IsAsMDS 1 C

/-- Definitional unfolding of `IsAMDS`. -/
theorem isAMDS_def (C : LinearCode F ι) : IsAMDS C ↔ IsAsMDS 1 C := by rfl

/-- Characterization of `IsAMDS`. -/
@[simp]
theorem isAMDS_iff (C : LinearCode F ι) :
    IsAMDS C ↔ C ≠ ⊥ ∧ singletonDefect C = 1 := by
  rw [isAMDS_def, isAsMDS_def]

/-- For any linear code `C ≤ ι → F` over a finite field `F` with dimension `k ≥ 2` and Singleton
defect `δ = singletonDefect C`, `k + δ ≤ n ∧ n ≤ (δ + 1) * (q + 1) + k - 2`. -/
theorem singletonDefect_length_bounds [Fintype F] {C : LinearCode F ι}
    (hk : 2 ≤ Module.finrank F C) :
    Module.finrank F C + singletonDefect C ≤ Fintype.card ι ∧
      Fintype.card ι ≤
        (singletonDefect C + 1) * (Fintype.card F + 1) + Module.finrank F C - 2 :=
  ⟨card_add_singletonDefect_le hk, card_le_add_one_mul_add_finrank_sub_two hk⟩

end Section21

/-- The maximum block length $m(k, F)$ of a `k`-dimensional MDS linear code over a finite field `F`
(defined as `sSup` of block lengths `n` admitting an `[n, k]` MDS code over `F`). -/
noncomputable def maxMDSLength (k : ℕ) (F : Type*) [Field F] [DecidableEq F] : ℕ :=
  sSup {n : ℕ | ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C}

/-- Definitional formula for `maxMDSLength`. -/
theorem maxMDSLength_def (k : ℕ) (F : Type*) [Field F] [DecidableEq F] :
    maxMDSLength k F =
      sSup {n : ℕ | ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C} := by rfl

private lemma bddAbove_mds_lengths {k : ℕ} (hk : 2 ≤ k) (F : Type*) [Field F] [Finite F]
    [DecidableEq F] :
    BddAbove {n : ℕ | ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C} := by
  classical
  let _ := Fintype.ofFinite F
  refine ⟨Fintype.card F + 1 + k - 2, ?_⟩
  rintro n ⟨C, hdim, hmds⟩
  have h := card_le_add_one_mul_add_finrank_sub_two (C := C) (hdim ▸ hk)
  rw [Fintype.card_fin, singletonDefect_eq_zero_of_isMDS hmds, hdim, zero_add, one_mul] at h
  exact h

/-- **Bush's identity (1952)**: over a finite field `F`, if `Fintype.card F ≤ k`, then the maximum
length of a `k`-dimensional MDS linear code over `F` is `k + 1`. -/
theorem maxMDSLength_eq_add_one_of_card_le {k : ℕ} (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hqk : Fintype.card F ≤ k) :
    maxMDSLength k F = k + 1 := by
  have hk2 : 2 ≤ k := Fintype.one_lt_card.trans_le hqk
  have hspc : k + 1 ∈ {n : ℕ | ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C} := by
    refine ⟨singleParityCheckCode F (Fin (k + 1)), ?_,
      isMDS_singleParityCheckCode (by simp; omega)⟩
    simp [finrank_singleParityCheckCode]
  rw [maxMDSLength_def]
  refine le_antisymm (csSup_le ⟨k + 1, hspc⟩ ?_) (le_csSup (bddAbove_mds_lengths hk2 F) hspc)
  rintro n ⟨C, hdim, hmds⟩
  have hle := card_le_finrank_add_one_of_isMDS_of_card_le hmds (hdim.symm ▸ hqk)
  rwa [Fintype.card_fin, hdim] at hle

/-- **Ball's prime-field MDS length bound (2012)**: for a prime `p` and `2 ≤ k ≤ p`, the maximum
length of a `k`-dimensional MDS linear code over `ZMod p` is at most `p + 1`. -/
theorem maxMDSLength_prime_le {p k : ℕ} [Fact p.Prime] (hk2 : 2 ≤ k) (hkp : k ≤ p) :
    maxMDSLength k (ZMod p) ≤ p + 1 := by
  have huniv : k ∈ {n : ℕ | ∃ C : LinearCode (ZMod p) (Fin n),
      Module.finrank (ZMod p) C = k ∧ IsMDS C} := by
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    exact ⟨⊤, by simp, isMDS_top⟩
  rw [maxMDSLength_def]
  refine csSup_le ⟨k, huniv⟩ ?_
  rintro n ⟨C, hdim, hmds⟩
  simpa using card_le_prime_add_one_of_isMDS hmds (hdim ▸ hk2) (hdim ▸ hkp)

/-! ### 2. Section 2.2: Linear Codes Over $\mathbb{Z}_{p^t}$, $p^t$-Type, Free Rank, and Remark 1 -/

section Section22

/-- The **$p^t$-type** $\kappa(E) = \log_{p^t}(|E|)$ of a code
$E \subseteq (\mathbb{Z}_{p^t})^\iota$. -/
noncomputable def ptType (p t : ℕ) {ι : Type*} (E : Set (ι → ZMod (p ^ t))) : ℝ :=
  Real.logb ((p ^ t : ℕ) : ℝ) (Nat.card E : ℝ)

/-- Definitional formula for `ptType`. -/
theorem ptType_def (p t : ℕ) {ι : Type*} (E : Set (ι → ZMod (p ^ t))) :
    ptType p t E = Real.logb ((p ^ t : ℕ) : ℝ) (Nat.card E : ℝ) := by rfl

/-- A code $E \subseteq (\mathbb{Z}_{p^t})^\iota$ has **integral $p^t$-type $\kappa$** if
$|E| = (p^t)^\kappa$. -/
def HasIntegralPtType (p t κ : ℕ) {ι : Type*} (E : Set (ι → ZMod (p ^ t))) : Prop :=
  Nat.card E = (p ^ t) ^ κ

/-- Definitional unfolding of `HasIntegralPtType`. -/
theorem hasIntegralPtType_def (p t κ : ℕ) {ι : Type*} (E : Set (ι → ZMod (p ^ t))) :
    HasIntegralPtType p t κ E ↔ Nat.card E = (p ^ t) ^ κ := by rfl

/-- Characterization of `HasIntegralPtType`. -/
@[simp]
theorem hasIntegralPtType_iff {p t κ : ℕ} {ι : Type*} {E : Set (ι → ZMod (p ^ t))} :
    HasIntegralPtType p t κ E ↔ Nat.card E = (p ^ t) ^ κ := by
  rw [hasIntegralPtType_def]

/-- If $E$ has integral $p^t$-type $\kappa$ (for $p$ prime and $t \ge 1$), then
`ptType p t E = κ`. -/
theorem HasIntegralPtType.ptType_eq {p t κ : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {ι : Type*}
    {E : Set (ι → ZMod (p ^ t))} (h : HasIntegralPtType p t κ E) :
    ptType p t E = (κ : ℝ) := by
  have hgt : (1 : ℝ) < ((p ^ t : ℕ) : ℝ) := by
    exact_mod_cast one_lt_pow₀ hp.one_lt (Nat.pos_iff_ne_zero.mp ht)
  rw [ptType_def, hasIntegralPtType_iff.mp h,
    show (((p ^ t) ^ κ : ℕ) : ℝ) = ((p ^ t : ℕ) : ℝ) ^ κ from Nat.cast_pow (p ^ t) κ,
    Real.logb_pow, Real.logb_self_eq_one hgt, mul_one]

/-- Conversely, for a nonempty finite code $E \subseteq (\mathbb{Z}_{p^t})^\iota$ ($p$ prime,
$t \ge 1$), `ptType p t E = κ` holds if and only if $E$ has integral $p^t$-type $\kappa$. -/
theorem ptType_eq_natCast_iff_hasIntegralPtType {p t κ : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    {ι : Type*} [Finite ι] {E : Set (ι → ZMod (p ^ t))} (hE : E.Nonempty) :
    ptType p t E = (κ : ℝ) ↔ HasIntegralPtType p t κ E := by
  refine ⟨fun hlog ↦ ?_, fun h ↦ h.ptType_eq hp ht⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have _ : Finite E := Set.toFinite E
  have _ : Nonempty E := hE.to_subtype
  have hcard_pos : (0 : ℝ) < (Nat.card E : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hb_pos : (0 : ℝ) < ((p ^ t : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos t
  have hb_ne : ((p ^ t : ℕ) : ℝ) ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ hp.one_lt (Nat.pos_iff_ne_zero.mp ht)).ne'
  rw [ptType_def] at hlog
  have hrpow := Real.rpow_logb hb_pos hb_ne hcard_pos
  rw [hlog, Real.rpow_natCast] at hrpow
  rw [hasIntegralPtType_iff]
  exact_mod_cast hrpow.symm

private lemma ptType_base_and_card_pos {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {ι : Type*}
    [Finite ι] {E : Set (ι → ZMod (p ^ t))} (hE : E.Nonempty) :
    (1 : ℝ) < ((p ^ t : ℕ) : ℝ) ∧ 1 ≤ Nat.card E := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  have _ : Finite E := Set.toFinite E
  have _ : Nonempty E := hE.to_subtype
  exact ⟨by exact_mod_cast one_lt_pow₀ hp.one_lt (Nat.pos_iff_ne_zero.mp ht),
    Nat.succ_le_of_lt Nat.card_pos⟩

/-- For $p$ prime, $t \ge 1$, and a nonempty code $E \subseteq (\mathbb{Z}_{p^t})^\iota$,
`ptType p t E ≥ 0`. -/
theorem ptType_nonneg {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {ι : Type*} [Finite ι]
    {E : Set (ι → ZMod (p ^ t))} (hE : E.Nonempty) :
    0 ≤ ptType p t E := by
  obtain ⟨hb, hc1⟩ := ptType_base_and_card_pos hp ht hE
  rw [ptType_def]
  exact Real.logb_nonneg hb (by exact_mod_cast hc1)

/-- Lower-bound characterization of `⌊ptType p t E⌋₊`: for a nonempty code $E$ over
$\mathbb{Z}_{p^t}$ ($p$ prime, $t \ge 1$), `m ≤ ⌊ptType p t E⌋₊` iff `(p ^ t) ^ m ≤ Nat.card E`. -/
theorem le_floor_ptType_iff {p t m : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {ι : Type*} [Finite ι]
    {E : Set (ι → ZMod (p ^ t))} (hE : E.Nonempty) :
    m ≤ ⌊ptType p t E⌋₊ ↔ (p ^ t) ^ m ≤ Nat.card E := by
  obtain ⟨hb, hc1⟩ := ptType_base_and_card_pos hp ht hE
  have hc_pos : (0 : ℝ) < (Nat.card E : ℝ) := by exact_mod_cast hc1
  have hpow_pos : (0 : ℝ) < (((p ^ t) ^ m : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.pos t) m
  rw [Nat.le_floor_iff (ptType_nonneg hp ht hE), ptType_def]
  have hm_eq : (m : ℝ) = Real.logb ((p ^ t : ℕ) : ℝ) (((p ^ t) ^ m : ℕ) : ℝ) := by
    rw [show (((p ^ t) ^ m : ℕ) : ℝ) = ((p ^ t : ℕ) : ℝ) ^ m from Nat.cast_pow (p ^ t) m,
      Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
  rw [hm_eq, Real.logb_le_logb hb hpow_pos hc_pos]
  exact_mod_cast Iff.rfl

/-- Strict upper-bound characterization of `ptType p t E`: for a nonempty code $E$ over
$\mathbb{Z}_{p^t}$ ($p$ prime, $t \ge 1$), `ptType p t E < m` iff `Nat.card E < (p ^ t) ^ m`. -/
theorem ptType_lt_natCast_iff {p t m : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {ι : Type*} [Finite ι]
    {E : Set (ι → ZMod (p ^ t))} (hE : E.Nonempty) :
    ptType p t E < (m : ℝ) ↔ Nat.card E < (p ^ t) ^ m := by
  obtain ⟨hb, hc1⟩ := ptType_base_and_card_pos hp ht hE
  have hc_pos : (0 : ℝ) < (Nat.card E : ℝ) := by exact_mod_cast hc1
  have hpow_pos : (0 : ℝ) < (((p ^ t) ^ m : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.pos t) m
  rw [ptType_def]
  have hm_eq : (m : ℝ) = Real.logb ((p ^ t : ℕ) : ℝ) (((p ^ t) ^ m : ℕ) : ℝ) := by
    rw [show (((p ^ t) ^ m : ℕ) : ℝ) = ((p ^ t : ℕ) : ℝ) ^ m from Nat.cast_pow (p ^ t) m,
      Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
  rw [hm_eq, Real.logb_lt_logb_iff hb hc_pos hpow_pos]
  exact_mod_cast Iff.rfl

/-- If `ptType p t E < n` for a nonempty code $E$ over $\mathbb{Z}_{p^t}$ ($p$ prime, $t \ge 1$),
then `⌊ptType p t E⌋₊ < n`. -/
theorem floor_ptType_lt_of_lt {p t n : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {ι : Type*} [Finite ι]
    {E : Set (ι → ZMod (p ^ t))} (hE : E.Nonempty) (hlt : ptType p t E < (n : ℝ)) :
    ⌊ptType p t E⌋₊ < n := by
  by_cases hn : n = 0
  · subst hn
    have hnn : 0 ≤ ptType p t E := ptType_nonneg hp ht hE
    linarith [show ptType p t E < 0 by simpa using hlt]
  · exact (Nat.floor_lt' hn).mpr hlt

/-- Exact formula for `ptType` of a linear code $C \le (\mathbb{Z}_{p^t})^\iota$:
`ptType p t C = ((Nat.card C).factorization p : ℝ) / t`. -/
theorem ptType_linearCode_eq {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*} [Finite ι]
    (C : LinearCode (ZMod (p ^ t)) ι) :
    ptType p t (C : Set (ι → ZMod (p ^ t))) =
      ((Nat.card C).factorization p : ℝ) / (t : ℝ) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  classical
  let _ := Fintype.ofFinite ι
  have hdvd : Nat.card C ∣ p ^ (t * Fintype.card ι) := by
    have h1 : Nat.card C ∣ Nat.card (ι → ZMod (p ^ t)) :=
      ⟨C.toAddSubgroup.index, (AddSubgroup.card_mul_index C.toAddSubgroup).symm⟩
    rwa [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := ι), ← pow_mul] at h1
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hfac : (Nat.card C).factorization p = e := by
    rw [he, hp.factorization_pow, Finsupp.single_eq_same]
  have hcoe : Nat.card (C : Set (ι → ZMod (p ^ t))) = Nat.card C := rfl
  have hb_pos : (0 : ℝ) < ((p ^ t : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos t
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht)
  have hb_gt : (1 : ℝ) < ((p ^ t : ℕ) : ℝ) := by
    exact_mod_cast one_lt_pow₀ hp.one_lt (Nat.pos_iff_ne_zero.mp ht)
  have hrpow : (((p ^ t : ℕ) : ℝ)) ^ ((e : ℝ) / (t : ℝ)) = ((p ^ e : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) t,
      ← Real.rpow_mul hp_pos.le, mul_div_cancel₀ _ ht_ne, Real.rpow_natCast]
  rw [ptType_def, hcoe, hfac, he, ← hrpow, Real.logb_rpow hb_pos hb_gt.ne']

/-- The **free rank** $k_1 = u_p(t - 1, C)$ of a linear code $C \le (\mathbb{Z}_{p^t})^\iota$. -/
noncomputable def freeRank {p t : ℕ} {ι : Type*} (C : LinearCode (ZMod (p ^ t)) ι) : ℕ :=
  AddCommGroup.ulmInvariant C p (t - 1)

/-- Definitional formula for `freeRank`. -/
theorem freeRank_def {p t : ℕ} {ι : Type*} (C : LinearCode (ZMod (p ^ t)) ι) :
    freeRank C = AddCommGroup.ulmInvariant C p (t - 1) := by rfl

/-- A linear code $C \le (\mathbb{Z}_{p^t})^\iota$ is **free** if its free rank equals its rank. -/
def IsFreeLinearCode {p t : ℕ} {ι : Type*} (C : LinearCode (ZMod (p ^ t)) ι) : Prop :=
  freeRank C = AddCommGroup.pRank C p

/-- Definitional unfolding of `IsFreeLinearCode`. -/
theorem isFreeLinearCode_def {p t : ℕ} {ι : Type*} (C : LinearCode (ZMod (p ^ t)) ι) :
    IsFreeLinearCode C ↔ freeRank C = AddCommGroup.pRank C p := by rfl

/-- A linear code over $\mathbb{Z}_{p^t}$ ($p$ prime, $t \ge 1$) is free if and only if
$|C| = (p^t)^{r_p(C)}$. -/
theorem isFreeLinearCode_iff_natCard_eq {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ι : Type*} [Finite ι] (C : LinearCode (ZMod (p ^ t)) ι) :
    IsFreeLinearCode C ↔ Nat.card C = (p ^ t) ^ AddCommGroup.pRank C p := by
  rw [isFreeLinearCode_def, freeRank_def,
    ← LinearCode.natCard_eq_pow_mul_pRank_iff_ulmInvariant_eq ht C]

/-- **Primary Ulm isomorphism** for a linear code $C \le (\mathbb{Z}_{p^t})^\iota$ ($p$ prime):
$C \cong \bigoplus_{j = 0}^{t - 1} (\mathbb{Z}_{p^{j + 1}})^{u_p(j, C)}$. -/
theorem exists_ulm_addEquiv_linearCode {p t : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    (C : LinearCode (ZMod (p ^ t)) ι) :
    Nonempty (C ≃+ ∀ j : Fin t, Fin (AddCommGroup.ulmInvariant C p j) → ZMod (p ^ (j.1 + 1))) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ t) := ⟨pow_ne_zero t hp.ne_zero⟩
  classical
  let _ := Fintype.ofFinite ι
  have : ∀ j : Fin t, NeZero (p ^ (j.1 + 1)) := fun j ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  refine AddCommGroup.nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq.mpr fun q k hq ↦ ?_
  rw [AddCommGroup.ulmInvariant_pi _ hq k]
  simp_rw [AddCommGroup.ulmInvariant_pi _ hq k,
    AddCommGroup.ulmInvariant_zmod_prime_pow hq hp _ k, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]
  by_cases hqp : q = p
  · subst hqp
    by_cases hkt : k < t
    · rw [Finset.sum_eq_single ⟨k, hkt⟩]
      · simp
      · intro j _ hne
        simp [show (j : ℕ) ≠ k from fun h ↦ hne (Fin.ext h)]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · have hge : t ≤ k := Nat.le_of_not_lt hkt
      have hbot : AddCommGroup.ulmSubgroup C q k = ⊥ := by
        rw [AddSubgroup.eq_bot_iff_forall]
        intro x hx
        rcases AddCommGroup.mem_ulmSubgroup_iff.mp hx with ⟨⟨y, rfl⟩, -⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        rw [pow_add, mul_comm, mul_nsmul']
        have hy : q ^ t • y = 0 := Subtype.ext <| funext fun i ↦ by
          change (q ^ t • y.1) i = 0
          rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [hy, nsmul_zero]
      have h0 : AddCommGroup.ulmInvariant C q k = 0 := by
        have : Subsingleton (AddCommGroup.ulmSubgroup C q k) := by rw [hbot]; infer_instance
        have : Subsingleton (AddCommGroup.UlmQuotient C q k) :=
          Function.Surjective.subsingleton (AddCommGroup.ulmQuotientMk_surjective C q k)
        have hcard1 : Nat.card (AddCommGroup.UlmQuotient C q k) = 1 :=
          Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
        rw [AddCommGroup.ulmInvariant_def, hcard1, Nat.factorization_one, Finsupp.zero_apply]
      rw [h0]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show (j : ℕ) ≠ k by omega]
  · have hdvd : Nat.card C ∣ p ^ (t * Fintype.card ι) := by
      have h1 : Nat.card C ∣ Nat.card (ι → ZMod (p ^ t)) :=
        ⟨C.toAddSubgroup.index, (AddSubgroup.card_mul_index C.toAddSubgroup).symm⟩
      rwa [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := ι), ← pow_mul] at h1
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hfac0 : (Nat.card C).factorization q ≤ k := by
      rw [hm, hp.factorization_pow, Finsupp.single_eq_of_ne hqp]
      exact Nat.zero_le k
    rw [AddCommGroup.ulmInvariant_eq_zero_of_le_factorization hq hfac0]
    symm
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hqp]

/-- For any linear code $C \le (\mathbb{Z}_{p^t})^\iota$ of rank $K = r_p(C)$ ($p$ prime,
$t \ge 1$), $p^K \le |C| \le p^{t K}$, $(K : \mathbb{R}) / t \le \kappa(C) \le K$, and
$K / t \le \lfloor \kappa(C) \rfloor_+$. -/
theorem ptType_bounds_of_pRank {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*} [Finite ι]
    (C : LinearCode (ZMod (p ^ t)) ι) :
    p ^ AddCommGroup.pRank C p ≤ Nat.card C ∧
      Nat.card C ≤ p ^ (t * AddCommGroup.pRank C p) ∧
      (AddCommGroup.pRank C p : ℝ) / (t : ℝ) ≤ ptType p t (C : Set (ι → ZMod (p ^ t))) ∧
      ptType p t (C : Set (ι → ZMod (p ^ t))) ≤ (AddCommGroup.pRank C p : ℝ) ∧
      AddCommGroup.pRank C p / t ≤ ⌊ptType p t (C : Set (ι → ZMod (p ^ t)))⌋₊ := by
  have hp : p.Prime := Fact.out
  have h1 := LinearCode.pow_pRank_le_natCard C
  have h2 := LinearCode.natCard_le_pow_mul_pRank C
  have hfac_lo : AddCommGroup.pRank C p ≤ (Nat.card C).factorization p := by
    rw [Nat.factorization_def _ hp, ← Nat.padicValNat_def]
    exact LinearCode.pRank_le_padicValNat_natCard C
  have hfac_hi : (Nat.card C).factorization p ≤ t * AddCommGroup.pRank C p := by
    rw [Nat.factorization_def _ hp, ← Nat.padicValNat_def]
    exact LinearCode.padicValNat_natCard_le_mul_pRank C
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [ptType_linearCode_eq ht C]
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hfac_lo) ht_pos.le
  · rw [div_le_iff₀ ht_pos, mul_comm]
    exact_mod_cast hfac_hi
  · rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg _) ht_pos.le), le_div_iff₀ ht_pos]
    have hdiv : AddCommGroup.pRank C p / t * t ≤ AddCommGroup.pRank C p := Nat.div_mul_le_self _ _
    exact_mod_cast hdiv.trans hfac_lo

/-- **Singleton bound for linear codes over $\mathbb{Z}_{p^t}$**: for prime $p$, $t \ge 1$, and
any nonzero linear code $C \le (\mathbb{Z}_{p^t})^\iota$ of rank $K = r_p(C)$ and minimum Hamming
distance $d$, $K + d \le |\iota| + 1$, hence $d \le |\iota| - K + 1$. -/
theorem singleton_bound_prime_pow {p t : ℕ} [Fact p.Prime] (ht : 1 ≤ t) {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod (p ^ t)) ι} (hC : C ≠ ⊥) :
    AddCommGroup.pRank C p + (C : Set (ι → ZMod (p ^ t))).hammingMinDist ≤ Fintype.card ι + 1 ∧
      (C : Set (ι → ZMod (p ^ t))).hammingMinDist ≤
        Fintype.card ι - AddCommGroup.pRank C p + 1 := by
  have h1 := LinearCode.pRank_add_hammingMinDist_le_card_add_one ht hC
  have h2 := LinearCode.pRank_le_card C
  exact ⟨h1, by omega⟩

end Section22

/-! ### 3. Section 2.3: Prime-Field Bridges for Lee Distance and $\Phi(n, k, p)$ -/

section Section23

/-- Ring isomorphism `ZMod (p ^ 1) ≃+* ZMod p`. -/
def zmodPowOneRingEquiv (p : ℕ) : ZMod (p ^ 1) ≃+* ZMod p :=
  ZMod.ringEquivCongr (pow_one p)

/-- `zmodPowOneRingEquiv` preserves element Lee weights. -/
@[simp]
theorem leeWeight_zmodPowOneRingEquiv {p : ℕ} (a : ZMod (p ^ 1)) :
    ZMod.leeWeight (zmodPowOneRingEquiv p a) = ZMod.leeWeight a := by
  have hval : (zmodPowOneRingEquiv p a).val = a.val :=
    ZMod.ringEquivCongr_val (pow_one p) a
  rw [ZMod.leeWeight_def, ZMod.leeWeight_def, hval]
  simp

/-- `zmodPowOneRingEquiv.symm` preserves element Lee weights. -/
@[simp]
theorem leeWeight_zmodPowOneRingEquiv_symm {p : ℕ} (a : ZMod p) :
    ZMod.leeWeight ((zmodPowOneRingEquiv p).symm a) = ZMod.leeWeight a := by
  have hval : ((zmodPowOneRingEquiv p).symm a).val = a.val := by
    rw [zmodPowOneRingEquiv, ZMod.ringEquivCongr_symm]
    exact ZMod.ringEquivCongr_val (pow_one p).symm a
  rw [ZMod.leeWeight_def, ZMod.leeWeight_def, hval]
  simp

/-- Coordinatewise additive equivalence `(ι → ZMod (p ^ 1)) ≃+ (ι → ZMod p)`. -/
def zmodPowOneWordEquiv (p : ℕ) (ι : Type*) : (ι → ZMod (p ^ 1)) ≃+ (ι → ZMod p) :=
  AddEquiv.piCongrRight fun _ ↦ (zmodPowOneRingEquiv p).toAddEquiv

/-- `zmodPowOneWordEquiv` preserves word Lee weight. -/
@[simp]
theorem leeNorm_zmodPowOneWordEquiv {p : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod (p ^ 1)) :
    leeNorm (zmodPowOneWordEquiv p ι x) = leeNorm x := by
  simp [leeNorm_def, zmodPowOneWordEquiv]

/-- `zmodPowOneWordEquiv.symm` preserves word Lee weight. -/
@[simp]
theorem leeNorm_zmodPowOneWordEquiv_symm {p : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod p) :
    leeNorm ((zmodPowOneWordEquiv p ι).symm x) = leeNorm x := by
  simp [leeNorm_def, zmodPowOneWordEquiv]

/-- `zmodPowOneWordEquiv` preserves word Lee distance. -/
@[simp]
theorem leeDist_zmodPowOneWordEquiv {p : ℕ} {ι : Type*} [Fintype ι]
    (x y : ι → ZMod (p ^ 1)) :
    leeDist (zmodPowOneWordEquiv p ι x) (zmodPowOneWordEquiv p ι y) = leeDist x y := by
  rw [leeDist_def, ← map_sub, leeNorm_zmodPowOneWordEquiv, leeDist_def]

/-- `zmodPowOneWordEquiv.symm` preserves word Lee distance. -/
@[simp]
theorem leeDist_zmodPowOneWordEquiv_symm {p : ℕ} {ι : Type*} [Fintype ι] (x y : ι → ZMod p) :
    leeDist ((zmodPowOneWordEquiv p ι).symm x) ((zmodPowOneWordEquiv p ι).symm y) =
      leeDist x y := by
  rw [leeDist_def, ← map_sub, leeNorm_zmodPowOneWordEquiv_symm, leeDist_def]

/-- Order-preserving bijection between `LinearCode (ZMod (p ^ 1)) ι` and `LinearCode (ZMod p) ι`. -/
def linearCodePowOneEquiv (p : ℕ) (ι : Type*) :
    LinearCode (ZMod (p ^ 1)) ι ≃ LinearCode (ZMod p) ι where
  toFun C := AddSubgroup.toZModSubmodule p
    (C.toAddSubgroup.map (zmodPowOneWordEquiv p ι).toAddMonoidHom)
  invFun D := AddSubgroup.toZModSubmodule (p ^ 1)
    (D.toAddSubgroup.map (zmodPowOneWordEquiv p ι).symm.toAddMonoidHom)
  left_inv C := by
    ext x
    simp [AddSubgroup.mem_map]
  right_inv D := by
    ext x
    simp [AddSubgroup.mem_map]

/-- `linearCodePowOneEquiv` preserves minimum Lee distance. -/
@[simp]
theorem leeMinDist_linearCodePowOneEquiv {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod (p ^ 1)) ι) :
    Set.leeMinDist (linearCodePowOneEquiv p ι C : Set (ι → ZMod p)) =
      Set.leeMinDist (C : Set (ι → ZMod (p ^ 1))) := by
  have himg : (linearCodePowOneEquiv p ι C : Set (ι → ZMod p)) =
      (zmodPowOneWordEquiv p ι) '' (C : Set (ι → ZMod (p ^ 1))) := by
    ext x; simp [linearCodePowOneEquiv, Set.mem_image]
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (NeZero.ne p)⟩
  rw [himg]
  exact Set.leeMinDist_image _ fun x _ y _ _ ↦ leeDist_zmodPowOneWordEquiv x y

/-- `linearCodePowOneEquiv.symm` preserves minimum Lee distance. -/
@[simp]
theorem leeMinDist_linearCodePowOneEquiv_symm {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
    (D : LinearCode (ZMod p) ι) :
    Set.leeMinDist ((linearCodePowOneEquiv p ι).symm D : Set (ι → ZMod (p ^ 1))) =
      Set.leeMinDist (D : Set (ι → ZMod p)) := by
  simpa using (leeMinDist_linearCodePowOneEquiv ((linearCodePowOneEquiv p ι).symm D)).symm

/-- For prime `p`, the `p`-rank of `C : LinearCode (ZMod (p ^ 1)) ι` equals the `ZMod p`-dimension
of `linearCodePowOneEquiv p ι C`. -/
theorem pRank_eq_finrank_linearCodePowOneEquiv {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    (C : LinearCode (ZMod (p ^ 1)) ι) :
    AddCommGroup.pRank C p = Module.finrank (ZMod p) (linearCodePowOneEquiv p ι C) := by
  have hp : p.Prime := Fact.out
  let D := linearCodePowOneEquiv p ι C
  have heqv : C ≃+ D :=
    { toFun := fun x ↦ ⟨zmodPowOneWordEquiv p ι x.1, by
        change zmodPowOneWordEquiv p ι x.1 ∈
          C.toAddSubgroup.map (zmodPowOneWordEquiv p ι).toAddMonoidHom
        exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨(zmodPowOneWordEquiv p ι).symm y.1, by
        obtain ⟨x, hx, hxy⟩ := (show y.1 ∈
          C.toAddSubgroup.map (zmodPowOneWordEquiv p ι).toAddMonoidHom from y.2)
        have hx_eq : (zmodPowOneWordEquiv p ι).symm y.1 = x := by
          rw [← hxy]; exact (zmodPowOneWordEquiv p ι).symm_apply_apply x
        rwa [hx_eq]⟩
      left_inv := fun x ↦ Subtype.ext ((zmodPowOneWordEquiv p ι).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((zmodPowOneWordEquiv p ι).apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add (zmodPowOneWordEquiv p ι) x₁.1 x₂.1) }
  have htor : AddSubgroup.torsionBy D (p : ℤ) = ⊤ := by
    ext y
    simp only [AddSubgroup.mem_top, iff_true, AddSubgroup.torsionBy.nsmul_iff]
    apply Subtype.ext
    ext i
    simp [nsmul_eq_mul]
  classical
  let _ := Fintype.ofFinite D
  have hcard : p ^ AddCommGroup.pRank D p = p ^ Module.finrank (ZMod p) D := by
    rw [← AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp, htor, AddSubgroup.card_top,
      Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card p]
  rw [AddCommGroup.pRank_congr heqv p]
  exact Nat.pow_right_injective hp.two_le hcard

/-- Prime-field characterization of $\Phi(n, k, p) = \mathrm{mldrMaxLeeMinDist}\ n\ k\ p\ 1$ over
`LinearCode (ZMod p) (Fin n)` with `Module.finrank (ZMod p) C = k`. -/
theorem mldrMaxLeeMinDist_one_eq_sSup_finrank {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    mldrMaxLeeMinDist n k p 1 =
      sSup {d | ∃ C : LinearCode (ZMod p) (Fin n),
        Module.finrank (ZMod p) C = k ∧ Set.leeMinDist (C : Set (Fin n → ZMod p)) = d} := by
  rw [mldrMaxLeeMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨C, hrank, hdist⟩
    refine ⟨linearCodePowOneEquiv p (Fin n) C, ?_, ?_⟩
    · rwa [← pRank_eq_finrank_linearCodePowOneEquiv C]
    · rwa [leeMinDist_linearCodePowOneEquiv]
  · rintro ⟨D, hdim, hdist⟩
    refine ⟨(linearCodePowOneEquiv p (Fin n)).symm D, ?_, ?_⟩
    · rw [pRank_eq_finrank_linearCodePowOneEquiv, Equiv.apply_symm_apply, hdim]
    · rwa [leeMinDist_linearCodePowOneEquiv_symm]

/-- Every linear code `C ≤ ι → ZMod p` ($p$ prime) satisfies
`Set.leeMinDist C ≤ mldrMaxLeeMinDist (Fintype.card ι) (Module.finrank (ZMod p) C) p 1`. -/
theorem leeMinDist_le_mldrMaxLeeMinDist_one {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod p) ι) :
    Set.leeMinDist (C : Set (ι → ZMod p)) ≤
      mldrMaxLeeMinDist (Fintype.card ι) (Module.finrank (ZMod p) C) p 1 := by
  let C' := (linearCodePowOneEquiv p ι).symm C
  have hle := leeMinDist_le_mldrMaxLeeMinDist C'
  rwa [leeMinDist_linearCodePowOneEquiv_symm, pRank_eq_finrank_linearCodePowOneEquiv,
    Equiv.apply_symm_apply] at hle

/-- For prime `p` and `k ≤ n`, there exists a `k`-dimensional linear code `C ≤ Fin n → ZMod p`
attaining `mldrMaxLeeMinDist n k p 1`. -/
theorem exists_linearCode_prime_leeMinDist_eq {n k p : ℕ} [Fact p.Prime]
    (hkn : k ≤ n) :
    ∃ C : LinearCode (ZMod p) (Fin n),
      Module.finrank (ZMod p) C = k ∧
        Set.leeMinDist (C : Set (Fin n → ZMod p)) = mldrMaxLeeMinDist n k p 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨C₀, hrank, hdist⟩ := exists_linearCode_leeMinDist_eq_mldrMaxLeeMinDist hp le_rfl hkn
  refine ⟨linearCodePowOneEquiv p (Fin n) C₀, ?_, ?_⟩
  · rwa [← pRank_eq_finrank_linearCodePowOneEquiv]
  · rwa [leeMinDist_linearCodePowOneEquiv]

/-- **Prime-field ray-averaging bound**: for any nonzero codeword `x ∈ C` of a linear code
`C ≤ ι → ZMod p` ($p$ prime), `(Set.leeMinDist C : ℚ) ≤ ZMod.avgNonzeroLeeWeight p * hammingNorm x`.
-/
theorem leeMinDist_le_avgNonzeroLeeWeight_mul_hammingNorm {p : ℕ} [Fact p.Prime] {ι : Type*}
    [Fintype ι] {C : LinearCode (ZMod p) ι} {x : ι → ZMod p} (hx : x ∈ C) (hx0 : x ≠ 0) :
    (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) ≤
      ZMod.avgNonzeroLeeWeight p * (hammingNorm x : ℚ) := by
  have hp : p.Prime := Fact.out
  let S : Finset (ZMod p) := Finset.univ.erase 0
  have hS_card : (S.card : ℚ) = (p : ℚ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Nat.cast_sub hp.one_le, Nat.cast_one]
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    linarith
  have hlo : ((p : ℚ) - 1) * (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) ≤
      ∑ c ∈ S, (leeNorm (c • x) : ℚ) := by
    rw [← hS_card, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    exact_mod_cast Set.leeMinDist_le_leeNorm C.zero_mem (C.smul_mem c hx) (smul_ne_zero hc0 hx0)
  have hsum : ∑ c ∈ S, (leeNorm (c • x) : ℚ) =
      (((p : ℚ) - 1) * ZMod.avgNonzeroLeeWeight p) * (hammingNorm x : ℚ) := by
    have hadd0 : ∑ c ∈ S, (leeNorm (c • x) : ℚ) = ∑ c : ZMod p, (leeNorm (c • x) : ℚ) := by
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_smul, leeNorm_zero,
        Nat.cast_zero, zero_add]
    rw [hadd0]
    simp_rw [leeNorm_def, Pi.smul_apply, smul_eq_mul, Nat.cast_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : ι, ∑ c : ZMod p, (ZMod.leeWeight (c * x i) : ℚ) =
        if x i = 0 then 0 else ((p : ℚ) - 1) * ZMod.avgNonzeroLeeWeight p := by
      intro i
      split_ifs with hxi
      · simp [hxi]
      · change ∑ c : ZMod p, (ZMod.leeWeight ((Equiv.mulRight₀ (x i) hxi) c) : ℚ) = _
        rw [Equiv.sum_comp (Equiv.mulRight₀ (x i) hxi) (fun z ↦ (ZMod.leeWeight z : ℚ))]
        exact ZMod.sum_leeWeight_eq_sub_one_mul_avgNonzeroLeeWeight p
    simp_rw [hcoord]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (Finset.univ.filter fun i : ι ↦ x i ≠ 0).card = hammingNorm x := rfl
    rw [hcard_ne]
    ring
  nlinarith

/-- **Prime-field minimum-Hamming ray-averaging bound**: for any nonzero linear code
`C ≤ ι → ZMod p` ($p$ prime),
`(Set.leeMinDist C : ℚ) ≤ ZMod.avgNonzeroLeeWeight p * hammingMinDist C`. -/
theorem leeMinDist_le_avgNonzeroLeeWeight_mul_hammingMinDist {p : ℕ} [Fact p.Prime] {ι : Type*}
    [Fintype ι] {C : LinearCode (ZMod p) ι} (hC : C ≠ ⊥) :
    (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) ≤
      ZMod.avgNonzeroLeeWeight p * ((C : Set (ι → ZMod p)).hammingMinDist : ℚ) := by
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC <| by
    ext x
    exact ⟨fun hx ↦ AddSubgroup.mem_bot.mp (h ▸ hx),
      fun hx ↦ (Submodule.mem_bot _).mp hx ▸ C.zero_mem⟩
  obtain ⟨x, hx, hx0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC'
  rw [show (C : Set (ι → ZMod p)) = (C.toAddSubgroup : Set (ι → ZMod p)) from rfl, ← hwt]
  exact leeMinDist_le_avgNonzeroLeeWeight_mul_hammingNorm hx hx0

end Section23

end Papers.arxiv_2408_11107
