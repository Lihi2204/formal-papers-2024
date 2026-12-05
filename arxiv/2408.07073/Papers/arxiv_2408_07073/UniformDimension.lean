module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Higuera, Armando Reyes, "Uniform
   and couniform dimensions of inverse polynomial modules over skew Ore polynomials",
   arXiv:2408.07073v1, https://arxiv.org/abs/2408.07073v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.SupIndep
public import Papers.arxiv_2408_07073.Compatibility
public import Papers.arxiv_2408_07073.InversePolyModule
public import TauCeti.Algebra.Module.Submodule.Essential

import Mathlib.Data.Fintype.Card

/-!
# Uniform Dimension of Inverse Polynomial Modules

This module formalizes Section 3 (`\label{uniformdimension}`) of Sebastián Higuera and Armando
Reyes, *Uniform and couniform dimensions of inverse polynomial modules over skew Ore polynomials*,
`arXiv:2408.07073` (`math.RA`).

## Main declarations

- `Papers.«arxiv-2408.07073».IsUniformModule`, `Papers.«arxiv-2408.07073».IsUniformSubmodule`:
  uniform right $R$-modules and uniform submodules (`isUniformModule_iff_inf_ne_bot`,
  `isUniformSubmodule_iff`).
- `Papers.«arxiv-2408.07073».InversePolyModule.inversePolySubmodule_eq_bot_iff`,
  `inversePolySubmodule_strictMono`, `iSup_inversePolySubmodule`,
  `iSupIndep_inversePolySubmodule_iff`: lattice and direct-sum lifting properties of $N[x^{-1}]_A$.
- `Papers.«arxiv-2408.07073».essential_inversePolySubmodule`: Lemma 3.1
  (`\label{essentialmodule}`), showing that if $M_R$ is completely $(\sigma, \delta)$-compatible and
  $N_R \le M_R$ is essential, then $N[x^{-1}]_A \le M[x^{-1}]_A$ is essential.
- `Papers.«arxiv-2408.07073».uniform_inversePolySubmodule`: Lemma 3.2 (`\label{uniformmodule}`),
  showing that if $N_R \le M_R$ is uniform, then $N[x^{-1}]_A \le M[x^{-1}]_A$ is uniform.
- `Papers.«arxiv-2408.07073».HasUniformDimEq`, `Papers.«arxiv-2408.07073».rightUniformDim`,
  `Papers.«arxiv-2408.07073».rightUniformDim_inversePolyModule`: right uniform dimension
  $\mathrm{rudim}(M_R)$ and Theorem 3.3 (`\label{theoremuniform}`), proving
  $\mathrm{rudim}(M[x^{-1}]_A) = \mathrm{rudim}(M_R)$ under standard Lean axioms.

## Source correspondence

- `\label{essentialmodule}`: `essential_inversePolySubmodule`.
- `\label{uniformmodule}`: `uniform_inversePolySubmodule`.
- `\label{theoremuniform}`: `HasUniformDimEq`, `rightUniformDim`,
  `rightUniformDim_inversePolyModule`.

## Formalization notes

- In Lemma 3.1 (`\label{essentialmodule}`), the source writes
  $m(x)(x^{k-1}\sigma(r)) = m_k r x^{-1} - m_k \delta(r)$ for $0 \neq m(x) \in M[x^{-1}]_A$ of
  degree $k$, omitting the $k = 0$ case and the lower-degree term $m_{k-1}\sigma(r)$ when $k \ge 1$.
  Multiplying on the right by $x^k r$ yields
  $m(x) x^k r = m_k r x^0 \in N[x^{-1}]_A \setminus \{0\}$ uniformly for all $k \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2408_07073

open MulOpposite

universe u v

/-! ### 1. Uniform modules and uniform submodules -/

section UniformModule

/-- A right `R`-module `M` is **uniform** if it is nonzero (`Nontrivial M`) and every nonzero
submodule of `M` is essential in `M`. -/
def IsUniformModule (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  Nontrivial M ∧ ∀ N : Submodule Rᵐᵒᵖ M, N ≠ ⊥ → TauCeti.IsEssential N

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- A submodule `N` of `M` is **uniform** if it is a uniform right `R`-module. -/
def IsUniformSubmodule (N : Submodule Rᵐᵒᵖ M) : Prop :=
  IsUniformModule R N

/-- A right `R`-module is uniform iff it is nonzero and any two nonzero submodules have nonzero
intersection. -/
theorem isUniformModule_iff_inf_ne_bot :
    IsUniformModule R M ↔
      Nontrivial M ∧ ∀ N₁ N₂ : Submodule Rᵐᵒᵖ M, N₁ ≠ ⊥ → N₂ ≠ ⊥ → N₁ ⊓ N₂ ≠ ⊥ := by
  refine ⟨fun ⟨hnt, hess⟩ ↦ ⟨hnt, fun N₁ N₂ h₁ h₂ hinf ↦
      h₂ (TauCeti.isEssential_iff.mp (hess N₁ h₁) N₂ hinf)⟩,
    fun ⟨hnt, hinf⟩ ↦ ⟨hnt, fun N hN ↦ TauCeti.isEssential_iff.mpr fun K hK ↦ ?_⟩⟩
  by_contra hK0
  exact hinf N K hN hK0 hK

/-- A submodule `N` of `M` is uniform iff it is nonzero and any two nonzero submodules of `M`
contained in `N` have nonzero intersection. -/
theorem isUniformSubmodule_iff (N : Submodule Rᵐᵒᵖ M) :
    IsUniformSubmodule N ↔
      Nontrivial N ∧
        ∀ N₁ N₂ : Submodule Rᵐᵒᵖ M, N₁ ≤ N → N₂ ≤ N → N₁ ≠ ⊥ → N₂ ≠ ⊥ → N₁ ⊓ N₂ ≠ ⊥ := by
  rw [IsUniformSubmodule, isUniformModule_iff_inf_ne_bot]
  refine and_congr_right fun _ ↦ ⟨fun h N₁ N₂ h₁ h₂ h₁0 h₂0 ↦ ?_, fun h K₁ K₂ h₁ h₂ ↦ ?_⟩
  · have hK₁ : N₁.comap N.subtype ≠ ⊥ := by
      intro hbot
      apply h₁0
      have hmap : (N₁.comap N.subtype).map N.subtype = N ⊓ N₁ := Submodule.map_comap_subtype N N₁
      rw [hbot, Submodule.map_bot, inf_of_le_right h₁] at hmap
      exact hmap.symm
    have hK₂ : N₂.comap N.subtype ≠ ⊥ := by
      intro hbot
      apply h₂0
      have hmap : (N₂.comap N.subtype).map N.subtype = N ⊓ N₂ := Submodule.map_comap_subtype N N₂
      rw [hbot, Submodule.map_bot, inf_of_le_right h₂] at hmap
      exact hmap.symm
    intro hinf0
    apply h _ _ hK₁ hK₂
    rw [← Submodule.comap_inf, hinf0, Submodule.comap_bot]
    exact Submodule.ker_subtype N
  · have hN₁ : K₁.map N.subtype ≠ ⊥ := by
      intro hbot
      apply h₁
      rw [← Submodule.comap_map_eq_of_injective N.injective_subtype K₁, hbot, Submodule.comap_bot]
      exact Submodule.ker_subtype N
    have hN₂ : K₂.map N.subtype ≠ ⊥ := by
      intro hbot
      apply h₂
      rw [← Submodule.comap_map_eq_of_injective N.injective_subtype K₂, hbot, Submodule.comap_bot]
      exact Submodule.ker_subtype N
    have hinf := h (K₁.map N.subtype) (K₂.map N.subtype)
      (Submodule.map_subtype_le N K₁) (Submodule.map_subtype_le N K₂) hN₁ hN₂
    intro hKinf
    apply hinf
    have hcomap : (K₁.map N.subtype ⊓ K₂.map N.subtype).comap N.subtype = ⊥ := by
      rw [Submodule.comap_inf,
        Submodule.comap_map_eq_of_injective N.injective_subtype K₁,
        Submodule.comap_map_eq_of_injective N.injective_subtype K₂, hKinf]
    have hmap := congrArg (Submodule.map N.subtype) hcomap
    rw [Submodule.map_comap_subtype,
      inf_of_le_right (inf_le_of_left_le (Submodule.map_subtype_le N K₁)),
      Submodule.map_bot] at hmap
    exact hmap

lemma IsUniformSubmodule.nontrivial {N : Submodule Rᵐᵒᵖ M} (hN : IsUniformSubmodule N) :
    Nontrivial N :=
  hN.1

lemma IsUniformSubmodule.ne_bot {N : Submodule Rᵐᵒᵖ M} (hN : IsUniformSubmodule N) :
    N ≠ ⊥ :=
  Submodule.nontrivial_iff_ne_bot.mp hN.1

lemma IsUniformSubmodule.inf_ne_bot {N : Submodule Rᵐᵒᵖ M} (hN : IsUniformSubmodule N)
    {N₁ N₂ : Submodule Rᵐᵒᵖ M} (h₁ : N₁ ≤ N) (h₂ : N₂ ≤ N) (h₁0 : N₁ ≠ ⊥) (h₂0 : N₂ ≠ ⊥) :
    N₁ ⊓ N₂ ≠ ⊥ :=
  (isUniformSubmodule_iff N).mp hN |>.2 N₁ N₂ h₁ h₂ h₁0 h₂0

lemma IsUniformSubmodule.mono {N K : Submodule Rᵐᵒᵖ M} (hN : IsUniformSubmodule N)
    (hKN : K ≤ N) (hK0 : K ≠ ⊥) : IsUniformSubmodule K := by
  rw [isUniformSubmodule_iff]
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hK0, fun N₁ N₂ h₁ h₂ h₁0 h₂0 ↦ ?_⟩
  exact hN.inf_ne_bot (h₁.trans hKN) (h₂.trans hKN) h₁0 h₂0

lemma isUniformModule_iff_top :
    IsUniformModule R M ↔ IsUniformSubmodule (⊤ : Submodule Rᵐᵒᵖ M) := by
  rw [isUniformModule_iff_inf_ne_bot, isUniformSubmodule_iff]
  refine and_congr (Submodule.topEquiv.toEquiv.nontrivial_congr).symm ?_
  simp

end UniformModule

/-! ### 2. Lattice and direct-sum lifting properties of $N[x^{-1}]_A$ -/

namespace InversePolyModule

section LiftLattice

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
  (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)

lemma inversePolySubmodule_le_iff (N₁ N₂ : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    inversePolySubmodule (M := M) σ δ hδ hcompat N₁ ≤
      inversePolySubmodule (M := M) σ δ hδ hcompat N₂ ↔ N₁ ≤ N₂ := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  refine ⟨fun h m hm ↦ ?_, fun h f hf i ↦ h (hf i)⟩
  have hmon : (monomial 0 m : InversePolyModule R M) ∈
      inversePolySubmodule (M := M) σ δ hδ hcompat N₂ :=
    h ((monomial_mem_inversePolySubmodule_iff σ δ hδ hcompat N₁ 0 m).mpr hm)
  exact (monomial_mem_inversePolySubmodule_iff σ δ hδ hcompat N₂ 0 m).mp hmon

lemma inversePolySubmodule_mono :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    Monotone (inversePolySubmodule (M := M) σ δ hδ hcompat) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  intro N₁ N₂ h
  exact (inversePolySubmodule_le_iff σ δ hδ hcompat N₁ N₂ : _ ↔ _).mpr h

theorem inversePolySubmodule_strictMono :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    StrictMono (inversePolySubmodule (M := M) σ δ hδ hcompat) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  intro N₁ N₂ hlt
  have hmono : Monotone (inversePolySubmodule (M := M) σ δ hδ hcompat) :=
    inversePolySubmodule_mono σ δ hδ hcompat
  refine lt_of_le_of_ne (hmono hlt.le) fun heq ↦ ?_
  have hle : N₂ ≤ N₁ := (inversePolySubmodule_le_iff σ δ hδ hcompat N₂ N₁ : _ ↔ _).mp heq.ge
  exact not_le_of_gt hlt hle

@[simp]
theorem inversePolySubmodule_eq_bot_iff (N : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    inversePolySubmodule (M := M) σ δ hδ hcompat N = ⊥ ↔ N = ⊥ := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  refine ⟨fun h ↦ (Submodule.eq_bot_iff N).mpr fun m hm ↦ ?_,
    fun h ↦ (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_⟩
  · have hmon : (monomial 0 m : InversePolyModule R M) ∈
        inversePolySubmodule (M := M) σ δ hδ hcompat N :=
      (monomial_mem_inversePolySubmodule_iff σ δ hδ hcompat N 0 m).mpr hm
    rw [h, Submodule.mem_bot] at hmon
    simpa [coeff_monomial_self] using congrArg (fun g : InversePolyModule R M ↦ g.coeff 0) hmon
  · subst h
    ext i
    exact (Submodule.mem_bot Rᵐᵒᵖ).mp (hf i)

lemma inversePolySubmodule_inf (N₁ N₂ : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    inversePolySubmodule (M := M) σ δ hδ hcompat (N₁ ⊓ N₂) =
      inversePolySubmodule (M := M) σ δ hδ hcompat N₁ ⊓
        inversePolySubmodule (M := M) σ δ hδ hcompat N₂ := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  ext f
  simp [mem_inversePolySubmodule_iff, forall_and]

private lemma monomial_mem_iSup_inversePolySubmodule_of_mem_biSup {ι : Type*}
    (U : ι → Submodule Rᵐᵒᵖ M) (k : ℕ) (s : Finset ι) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    ∀ m ∈ ⨆ i ∈ s, U i, (monomial k m : InversePolyModule R M) ∈
      ⨆ i, inversePolySubmodule (M := M) σ δ hδ hcompat (U i) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hm
    rw [hm, monomial_zero_right]
    exact Submodule.zero_mem _
  | @insert i s hi ih =>
    intro m hm
    rw [Finset.iSup_insert] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm
    rw [monomial_add]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem i
        ((monomial_mem_inversePolySubmodule_iff σ δ hδ hcompat (U i) k a).mpr ha))
      (ih b hb)

private lemma iSup_inversePolySubmodule_type {ι : Type*}
    (U : ι → Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    (⨆ i, inversePolySubmodule (M := M) σ δ hδ hcompat (U i)) =
      inversePolySubmodule (M := M) σ δ hδ hcompat (⨆ i, U i) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  have hmono : Monotone (inversePolySubmodule (M := M) σ δ hδ hcompat) :=
    inversePolySubmodule_mono σ δ hδ hcompat
  refine le_antisymm
    (iSup_le fun i ↦ hmono (le_iSup U i))
    fun f hf ↦ ?_
  rw [eq_sum_range_topDeg f]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp (hf k)
  exact monomial_mem_iSup_inversePolySubmodule_of_mem_biSup σ δ hδ hcompat U k s (f.coeff k) hs

theorem iSup_inversePolySubmodule {ι : Sort*}
    (U : ι → Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    (⨆ i, inversePolySubmodule (M := M) σ δ hδ hcompat (U i)) =
      inversePolySubmodule (M := M) σ δ hδ hcompat (⨆ i, U i) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  rw [← PLift.down_surjective.iSup_comp (g := U),
    ← PLift.down_surjective.iSup_comp
      (g := fun i ↦ inversePolySubmodule (M := M) σ δ hδ hcompat (U i))]
  exact iSup_inversePolySubmodule_type σ δ hδ hcompat (fun p : PLift ι ↦ U p.down)

theorem iSupIndep_inversePolySubmodule_iff {ι : Sort*}
    (U : ι → Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    iSupIndep (fun i ↦ inversePolySubmodule (M := M) σ δ hδ hcompat (U i)) ↔ iSupIndep U := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  have hbot : ∀ K : Submodule Rᵐᵒᵖ M,
      inversePolySubmodule (M := M) σ δ hδ hcompat K = ⊥ ↔ K = ⊥ :=
    fun K ↦ inversePolySubmodule_eq_bot_iff σ δ hδ hcompat K
  refine forall_congr' fun i ↦ ?_
  have hbi :
      (⨆ (j) (_ : j ≠ i), inversePolySubmodule (M := M) σ δ hδ hcompat (U j)) =
        inversePolySubmodule (M := M) σ δ hδ hcompat (⨆ (j) (_ : j ≠ i), U j) := by
    rw [iSup_subtype', iSup_subtype']
    exact iSup_inversePolySubmodule σ δ hδ hcompat (fun p : {j // j ≠ i} ↦ U p.1)
  rw [hbi, disjoint_iff, disjoint_iff, ← inversePolySubmodule_inf, hbot]

end LiftLattice

end InversePolyModule

/-! ### 3. Essential and uniform submodule transfer (Lemmas 3.1 and 3.2) -/

section Transfer

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

private lemma rsmulA_mulXPow_topDeg_C (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (f : InversePolyModule R M) (r : R) :
    InversePolyModule.rsmulA σ δ f
        (SkewOrePoly.mulXPow hδ (InversePolyModule.topDeg f) (SkewOrePoly.C r)) =
      InversePolyModule.monomial 0 (rsmul (InversePolyModule.leadingCoeff f) r) := by
  rw [InversePolyModule.rsmulA_mulXPow,
    InversePolyModule.rsmulXPow_topDeg_eq_monomial_leadingCoeff,
    InversePolyModule.rsmulA_C, InversePolyModule.monomial_rsmulR]
  simp

section TransferThms

variable (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
  (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)

/-- Lemma 3.1 (`\label{essentialmodule}`): if `M_R` is completely `(σ, δ)`-compatible and
`N_R` is an essential submodule of `M_R`, then `N[x^{-1}]_A` is an essential submodule of
`M[x^{-1}]_A`. -/
theorem essential_inversePolySubmodule
    (_hM : IsCompletelyCompatible σ δ M)
    {N : Submodule Rᵐᵒᵖ M} (hN : TauCeti.IsEssential N) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    TauCeti.IsEssential (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro f hf
  obtain ⟨r, hrN, hr0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hN
    (InversePolyModule.leadingCoeff f) (InversePolyModule.leadingCoeff_ne_zero hf)
  have hr0' : rsmul (InversePolyModule.leadingCoeff f) (unop r) ≠ 0 := by
    simpa [rsmul_def] using hr0
  refine ⟨op (SkewOrePoly.mulXPow hδ (InversePolyModule.topDeg f) (SkewOrePoly.C (unop r))), ?_, ?_⟩
  · change InversePolyModule.rsmulA σ δ f
        (SkewOrePoly.mulXPow hδ (InversePolyModule.topDeg f) (SkewOrePoly.C (unop r))) ∈
      InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N
    rw [rsmulA_mulXPow_topDeg_C]
    exact (InversePolyModule.monomial_mem_inversePolySubmodule_iff σ δ hδ hcompat N 0 _).mpr hrN
  · change InversePolyModule.rsmulA σ δ f
        (SkewOrePoly.mulXPow hδ (InversePolyModule.topDeg f) (SkewOrePoly.C (unop r))) ≠ 0
    rw [rsmulA_mulXPow_topDeg_C]
    intro hzero
    apply hr0'
    simpa [InversePolyModule.coeff_monomial_self] using
      congrArg (fun g : InversePolyModule R M ↦ g.coeff 0) hzero

/-- Lemma 3.2 (`\label{uniformmodule}`): if `N_R` is a uniform submodule of `M_R`, then
`N[x^{-1}]_A` is a uniform submodule of `M[x^{-1}]_A`. -/
theorem uniform_inversePolySubmodule
    {N : Submodule Rᵐᵒᵖ M} (hN : IsUniformSubmodule N) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    IsUniformSubmodule (InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat N) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  rw [isUniformSubmodule_iff]
  refine ⟨?_, fun K₁ K₂ hK₁N hK₂N hK₁0 hK₂0 ↦ ?_⟩
  · have hntN : Nontrivial N := hN.nontrivial
    obtain ⟨x, hx0⟩ := exists_ne (0 : N)
    refine ⟨⟨0, ⟨(InversePolyModule.monomial 0 x.1 : InversePolyModule R M),
        (InversePolyModule.monomial_mem_inversePolySubmodule_iff σ δ hδ hcompat N 0 x.1).mpr x.2⟩,
      fun h0 ↦ hx0 (Subtype.ext ?_)⟩⟩
    have hcoeff := congrArg (fun p : InversePolyModule.inversePolySubmodule
        (M := M) σ δ hδ hcompat N ↦ p.1.coeff 0) h0
    simpa [InversePolyModule.coeff_monomial_self] using hcoeff.symm
  · obtain ⟨f, hfK₁, hf0⟩ := (Submodule.ne_bot_iff K₁).mp hK₁0
    obtain ⟨g, hgK₂, hg0⟩ := (Submodule.ne_bot_iff K₂).mp hK₂0
    let m := InversePolyModule.leadingCoeff f
    let m' := InversePolyModule.leadingCoeff g
    have hmN : m ∈ N := hK₁N hfK₁ (InversePolyModule.topDeg f)
    have hm'N : m' ∈ N := hK₂N hgK₂ (InversePolyModule.topDeg g)
    have hm0 : m ≠ 0 := InversePolyModule.leadingCoeff_ne_zero hf0
    have hm'0 : m' ≠ 0 := InversePolyModule.leadingCoeff_ne_zero hg0
    let L₁ : Submodule Rᵐᵒᵖ M := Submodule.span Rᵐᵒᵖ {m}
    let L₂ : Submodule Rᵐᵒᵖ M := Submodule.span Rᵐᵒᵖ {m'}
    have hL₁0 : L₁ ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hm0
    have hL₂0 : L₂ ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hm'0
    have hL₁N : L₁ ≤ N := (Submodule.span_singleton_le_iff_mem m N).mpr hmN
    have hL₂N : L₂ ≤ N := (Submodule.span_singleton_le_iff_mem m' N).mpr hm'N
    obtain ⟨z, ⟨hz₁, hz₂⟩, hz0⟩ :=
      (Submodule.ne_bot_iff (L₁ ⊓ L₂)).mp (hN.inf_ne_bot hL₁N hL₂N hL₁0 hL₂0)
    obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp hz₁
    obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp hz₂
    have hzK₁ : (InversePolyModule.monomial 0 z : InversePolyModule R M) ∈ K₁ := by
      have hsmul := K₁.smul_mem
        (op (SkewOrePoly.mulXPow hδ (InversePolyModule.topDeg f) (SkewOrePoly.C (unop r₁)))) hfK₁
      change InversePolyModule.rsmulA σ δ f
        (SkewOrePoly.mulXPow hδ (InversePolyModule.topDeg f)
          (SkewOrePoly.C (unop r₁))) ∈ K₁ at hsmul
      rwa [rsmulA_mulXPow_topDeg_C, show rsmul m (unop r₁) = z from hr₁] at hsmul
    have hzK₂ : (InversePolyModule.monomial 0 z : InversePolyModule R M) ∈ K₂ := by
      have hsmul := K₂.smul_mem
        (op (SkewOrePoly.mulXPow hδ (InversePolyModule.topDeg g) (SkewOrePoly.C (unop r₂)))) hgK₂
      change InversePolyModule.rsmulA σ δ g
        (SkewOrePoly.mulXPow hδ (InversePolyModule.topDeg g)
          (SkewOrePoly.C (unop r₂))) ∈ K₂ at hsmul
      rwa [rsmulA_mulXPow_topDeg_C, show rsmul m' (unop r₂) = z from hr₂] at hsmul
    intro hinf0
    have hmem0 : (InversePolyModule.monomial 0 z : InversePolyModule R M) = 0 := by
      rw [← Submodule.mem_bot (R := (SkewOrePoly R σ δ)ᵐᵒᵖ), ← hinf0]
      exact ⟨hzK₁, hzK₂⟩
    apply hz0
    simpa [InversePolyModule.coeff_monomial_self] using
      congrArg (fun p : InversePolyModule R M ↦ p.coeff 0) hmem0

end TransferThms

end Transfer

/-! ### 4. Right uniform dimension and Theorem 3.3 -/

section UniformDim

/-- `HasUniformDimEq R M n` asserts that `M_R` has finite right uniform dimension `n`
(Lam, Definition 6.2): there exist uniform submodules `U_0, ..., U_{n-1}` of `M_R` whose sum is
direct (`iSupIndep U`) and essential in `M_R`. -/
def HasUniformDimEq (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (n : ℕ) : Prop :=
  ∃ U : Fin n → Submodule Rᵐᵒᵖ M,
    (∀ i, IsUniformSubmodule (U i)) ∧ iSupIndep U ∧ TauCeti.IsEssential (⨆ i, U i)

/-- The **right uniform dimension** `rudim(M_R)` in `ℕ∞` (`n` if `HasUniformDimEq R M n`,
and `⊤` otherwise). -/
noncomputable def rightUniformDim (R : Type u) (M : Type v)
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] : ℕ∞ := by
  classical
  exact if h : ∃ n : ℕ, HasUniformDimEq R M n then (Nat.find h : ℕ∞) else ⊤

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

private lemma disjoint_sup_right_of_disjoint_sup_left_submodule
    {A B C : Submodule Rᵐᵒᵖ M} (hab : Disjoint A B) (hc : Disjoint C (A ⊔ B)) :
    Disjoint A (C ⊔ B) := by
  rw [disjoint_iff, Submodule.eq_bot_iff] at hab hc ⊢
  intro u ⟨huA, huCB⟩
  obtain ⟨c, hcC, b, hbB, rfl⟩ := Submodule.mem_sup.mp huCB
  have hc0 : c = 0 := by
    apply hc c
    refine ⟨hcC, ?_⟩
    have heq : c = (c + b) - b := (add_sub_cancel_right c b).symm
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left huA) (Submodule.mem_sup_right hbB)
  subst hc0
  rw [zero_add] at huA ⊢
  exact hab b ⟨huA, hbB⟩

private lemma exists_witness_step_finset {n : ℕ} {W : Submodule Rᵐᵒᵖ M}
    {X : Fin n → Submodule Rᵐᵒᵖ M} {S : Finset (Fin n)} (hSW : Disjoint W (⨆ i ∈ S, X i)) :
    ∀ D : Finset (Fin n), D ⊆ Finset.univ \ S → ¬ Disjoint W (⨆ i ∈ S ∪ D, X i) →
      ∃ (k : Fin n) (T : Finset (Fin n)),
        k ∉ S ∧ k ∉ T ∧ S ⊆ T ∧ Disjoint W (⨆ i ∈ T, X i) ∧ ¬ Disjoint W (X k ⊔ ⨆ i ∈ T, X i) := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ hnd
    rw [Finset.union_empty] at hnd
    exact absurd hSW hnd
  | insert k D' hkD' ih =>
    intro hsub hnd
    have hk_not_S : k ∉ S := (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self k D'))).2
    have hD'_sub : D' ⊆ Finset.univ \ S := (Finset.insert_subset_iff.mp hsub).2
    let T := S ∪ D'
    have hkT : k ∉ T := by simp [T, hk_not_S, hkD']
    have hsup_eq : (⨆ i ∈ S ∪ insert k D', X i) = X k ⊔ ⨆ i ∈ T, X i := by
      have hunion : S ∪ insert k D' = insert k T := by ext i; simp [T]
      rw [hunion, Finset.iSup_insert]
    rw [hsup_eq] at hnd
    by_cases hT : Disjoint W (⨆ i ∈ T, X i)
    · exact ⟨k, T, hk_not_S, hkT, Finset.subset_union_left, hT, hnd⟩
    · exact ih hD'_sub hT

private lemma iSup_update_ne {n : ℕ} (X : Fin n → Submodule Rᵐᵒᵖ M)
    (k : Fin n) (W₀ : Submodule Rᵐᵒᵖ M) :
    (⨆ (j) (_ : j ≠ k), Function.update X k W₀ j) = ⨆ (j) (_ : j ≠ k), X j := by
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
  · simp only [Function.update_of_ne hj]
    exact le_iSup₂ (f := fun u _ ↦ X u) j hj
  · have hle := le_iSup₂ (f := fun u (_ : u ≠ k) ↦ Function.update X k W₀ u) j hj
    simpa only [Function.update_of_ne hj] using hle

private lemma steinitz_update_iSupIndep {n : ℕ} {X : Fin n → Submodule Rᵐᵒᵖ M}
    (hX_indep : iSupIndep X) {k : Fin n} {W₀ : Submodule Rᵐᵒᵖ M}
    (hW₀Z : Disjoint W₀ (⨆ (j) (_ : j ≠ k), X j)) :
    iSupIndep (Function.update X k W₀) := by
  intro i
  by_cases hik : i = k
  · subst hik
    rw [Function.update_self, iSup_update_ne]
    exact hW₀Z
  · have hrest : (⨆ (j) (_ : j ≠ i), Function.update X k W₀ j) =
        W₀ ⊔ ⨆ (j) (_ : j ≠ i ∧ j ≠ k), X j := by
      refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (sup_le ?_ (iSup₂_le fun j hj ↦ ?_))
      · by_cases hjk : j = k
        · subst hjk; simp
        · simp only [Function.update_of_ne hjk]
          exact le_sup_of_le_right (le_iSup₂ (f := fun u (_ : u ≠ i ∧ u ≠ k) ↦ X u) j ⟨hj, hjk⟩)
      · have hle := le_iSup₂ (f := fun u (_ : u ≠ i) ↦ Function.update X k W₀ u) k (Ne.symm hik)
        simpa only [Function.update_self] using hle
      · have hle := le_iSup₂ (f := fun u (_ : u ≠ i) ↦ Function.update X k W₀ u) j hj.1
        simpa only [Function.update_of_ne hj.2] using hle
    rw [Function.update_of_ne hik, hrest]
    let Zᵢ := ⨆ (j) (_ : j ≠ i ∧ j ≠ k), X j
    have hXiZᵢ : Disjoint (X i) Zᵢ :=
      (hX_indep i).mono_right (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun u _ ↦ X u) j hj.1)
    have hXZ_le : X i ⊔ Zᵢ ≤ ⨆ (j) (_ : j ≠ k), X j :=
      sup_le (le_iSup₂ (f := fun u _ ↦ X u) i hik)
        (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun u _ ↦ X u) j hj.2)
    exact disjoint_sup_right_of_disjoint_sup_left_submodule hXiZᵢ (hW₀Z.mono_right hXZ_le)

private lemma steinitz_update_essential {n : ℕ} {X : Fin n → Submodule Rᵐᵒᵖ M}
    (hX_indep : iSupIndep X) (hX_ess : TauCeti.IsEssential (⨆ i, X i))
    {k : Fin n} (hXk_unif : IsUniformSubmodule (X k))
    {Y W₀ : Submodule Rᵐᵒᵖ M} (hYZ : Y ≤ ⨆ (j) (_ : j ≠ k), X j)
    {x y w : M} (hxXk : x ∈ X k) (hx0 : x ≠ 0) (hyY : y ∈ Y) (hxyw : x + y = w)
    (hW₀ : W₀ = Submodule.span Rᵐᵒᵖ {w}) :
    TauCeti.IsEssential (⨆ i, Function.update X k W₀ i) := by
  let Z := ⨆ (j) (_ : j ≠ k), X j
  have hsupX' : (⨆ i, Function.update X k W₀ i) = W₀ ⊔ Z := by
    rw [iSup_split_single (fun i ↦ Function.update X k W₀ i) k,
      Function.update_self, iSup_update_ne]
  have hsupX : (⨆ i, X i) = X k ⊔ Z := by
    rw [iSup_split_single X k]
  rw [hsupX', TauCeti.isEssential_iff]
  intro L hL
  apply TauCeti.isEssential_iff.mp hX_ess L
  rw [hsupX, Submodule.eq_bot_iff]
  by_contra hnot_bot
  push Not at hnot_bot
  obtain ⟨v, ⟨hvXZ, hvL⟩, hv0⟩ := hnot_bot
  obtain ⟨xv, hxvXk, zv, hzvZ, hxvzv⟩ := Submodule.mem_sup.mp hvXZ
  have hxv0 : xv ≠ 0 := by
    intro h0
    subst h0
    rw [zero_add] at hxvzv
    subst hxvzv
    apply hv0
    exact (Submodule.eq_bot_iff _).mp hL zv ⟨Submodule.mem_sup_right hzvZ, hvL⟩
  let L₁ : Submodule Rᵐᵒᵖ M := Submodule.span Rᵐᵒᵖ {x}
  let L₂ : Submodule Rᵐᵒᵖ M := Submodule.span Rᵐᵒᵖ {xv}
  have hL₁0 : L₁ ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hx0
  have hL₂0 : L₂ ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hxv0
  have hL₁Xk : L₁ ≤ X k := (Submodule.span_singleton_le_iff_mem x (X k)).mpr hxXk
  have hL₂Xk : L₂ ≤ X k := (Submodule.span_singleton_le_iff_mem xv (X k)).mpr hxvXk
  obtain ⟨u, ⟨hu₁, hu₂⟩, hu0⟩ :=
    (Submodule.ne_bot_iff (L₁ ⊓ L₂)).mp (hXk_unif.inf_ne_bot hL₁Xk hL₂Xk hL₁0 hL₂0)
  obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp hu₂
  have hr₂v_mem : r₂ • v ∈ (W₀ ⊔ Z) ⊓ L := by
    refine ⟨?_, L.smul_mem r₂ hvL⟩
    have heq : r₂ • v = r₁ • w + (r₂ • zv - r₁ • y) := by
      rw [← hxvzv, smul_add, hr₂, ← hr₁, ← hxyw, smul_add]
      abel
    rw [heq]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [hW₀]
      exact Submodule.mem_span_singleton.mpr ⟨r₁, rfl⟩
    · exact Z.sub_mem (Z.smul_mem r₂ hzvZ) (Z.smul_mem r₁ (hYZ hyY))
  have hr₂v0 : r₂ • v = 0 := (Submodule.eq_bot_iff _).mp hL _ hr₂v_mem
  have hu_in : u ∈ X k ⊓ Z := by
    refine ⟨hL₁Xk hu₁, ?_⟩
    have heq : u = r₂ • v - r₂ • zv := by
      rw [← hxvzv, smul_add, ← hr₂, add_sub_cancel_right]
    rw [heq, hr₂v0, zero_sub]
    exact Z.neg_mem (Z.smul_mem r₂ hzvZ)
  exact hu0 ((Submodule.eq_bot_iff _).mp (disjoint_iff.mp (hX_indep k)) u hu_in)

private lemma steinitz_exchange_step {n : ℕ} {X : Fin n → Submodule Rᵐᵒᵖ M}
    (hX_indep : iSupIndep X) (hX_ess : TauCeti.IsEssential (⨆ i, X i))
    {S : Finset (Fin n)} (hX_unif : ∀ i ∉ S, IsUniformSubmodule (X i))
    {W : Submodule Rᵐᵒᵖ M} (hW0 : W ≠ ⊥) (hSW : Disjoint W (⨆ i ∈ S, X i)) :
    ∃ (k : Fin n) (W₀ : Submodule Rᵐᵒᵖ M),
      k ∉ S ∧ W₀ ≤ W ∧ W₀ ≠ ⊥ ∧
      iSupIndep (Function.update X k W₀) ∧
      TauCeti.IsEssential (⨆ i, Function.update X k W₀ i) := by
  classical
  have hnot_univ : ¬ Disjoint W (⨆ i ∈ S ∪ (Finset.univ \ S), X i) := by
    have huniv : S ∪ (Finset.univ \ S) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ S)
    rw [huniv]
    have hsup_all : (⨆ i ∈ (Finset.univ : Finset (Fin n)), X i) = ⨆ i, X i := by simp
    rw [hsup_all, disjoint_iff]
    intro hdisj
    apply hW0
    exact TauCeti.isEssential_iff.mp hX_ess W (inf_comm (⨆ i, X i) W ▸ hdisj)
  obtain ⟨k, T, hkS, hkT, _, hTW, hTkW⟩ :=
    exists_witness_step_finset hSW (Finset.univ \ S) (Finset.Subset.refl _) hnot_univ
  let Y := ⨆ i ∈ T, X i
  let Z := ⨆ (j) (_ : j ≠ k), X j
  have hYZ : Y ≤ Z := by
    refine iSup₂_le fun i hi ↦ ?_
    have hik : i ≠ k := fun h ↦ hkT (h ▸ hi)
    exact le_iSup₂ (f := fun j _ ↦ X j) i hik
  have hinf_ne : W ⊓ (X k ⊔ Y) ≠ ⊥ := fun h ↦ hTkW (disjoint_iff.mpr h)
  obtain ⟨w, ⟨hwW, hwXY⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp hinf_ne
  obtain ⟨x, hxXk, y, hyY, hxyw⟩ := Submodule.mem_sup.mp hwXY
  have hx0 : x ≠ 0 := by
    intro hx
    subst hx
    rw [zero_add] at hxyw
    subst hxyw
    apply hw0
    exact (Submodule.mem_bot Rᵐᵒᵖ).mpr
      ((Submodule.eq_bot_iff _).mp (disjoint_iff.mp hTW) y ⟨hwW, hyY⟩)
  let W₀ : Submodule Rᵐᵒᵖ M := Submodule.span Rᵐᵒᵖ {w}
  have hW₀W : W₀ ≤ W := (Submodule.span_singleton_le_iff_mem w W).mpr hwW
  have hW₀0 : W₀ ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hw0
  have hW₀Z : Disjoint W₀ Z := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro u ⟨huW₀, huZ⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp huW₀
    have hrx : r • x ∈ X k ⊓ Z := by
      refine ⟨(X k).smul_mem r hxXk, ?_⟩
      have heq : r • x = r • w - r • y := by rw [← hxyw, smul_add, add_sub_cancel_right]
      rw [heq]
      exact Z.sub_mem huZ (Z.smul_mem r (hYZ hyY))
    have hrx0 : r • x = 0 :=
      (Submodule.eq_bot_iff _).mp (disjoint_iff.mp (hX_indep k)) _ hrx
    have hry : r • y ∈ W ⊓ Y := by
      refine ⟨?_, Y.smul_mem r hyY⟩
      have heq : r • y = r • w := by rw [← hxyw, smul_add, hrx0, zero_add]
      rw [heq]
      exact hW₀W huW₀
    have hry0 : r • y = 0 :=
      (Submodule.eq_bot_iff _).mp (disjoint_iff.mp hTW) _ hry
    rw [← hxyw, smul_add, hrx0, hry0, add_zero]
  exact ⟨k, W₀, hkS, hW₀W, hW₀0, steinitz_update_iSupIndep hX_indep hW₀Z,
    steinitz_update_essential hX_indep hX_ess (hX_unif k hkS) hYZ hxXk hx0 hyY hxyw rfl⟩

private theorem card_le_of_hasUniformDimEq {n m : ℕ}
    (hn : HasUniformDimEq R M n) {V : Fin m → Submodule Rᵐᵒᵖ M}
    (hV0 : ∀ j, V j ≠ ⊥) (hV_indep : iSupIndep V) : m ≤ n := by
  classical
  obtain ⟨U, hU_unif, hU_indep, hU_ess⟩ := hn
  suffices hinv : ∀ (t : ℕ) (ht : t ≤ m),
      ∃ (φ : Fin t ↪ Fin n) (X : Fin n → Submodule Rᵐᵒᵖ M),
        iSupIndep X ∧ TauCeti.IsEssential (⨆ i, X i) ∧
        (∀ s : Fin t, X (φ s) ≤ V ⟨s.1, Nat.lt_of_lt_of_le s.2 ht⟩) ∧
        (∀ i ∉ Finset.univ.map φ, IsUniformSubmodule (X i)) by
    obtain ⟨φ, _⟩ := hinv m le_rfl
    simpa using Fintype.card_le_of_injective φ φ.injective
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, U, hU_indep, hU_ess,
      fun s ↦ Fin.elim0 s, fun i _ ↦ hU_unif i⟩
  | succ t ih =>
    intro ht
    obtain ⟨φ, X, hX_indep, hX_ess, hXV, hX_unif⟩ := ih (Nat.le_of_succ_le ht)
    let W := V ⟨t, ht⟩
    let S := Finset.univ.map φ
    have hSW : Disjoint W (⨆ i ∈ S, X i) := by
      have hS_le : (⨆ i ∈ S, X i) ≤ ⨆ (j) (_ : j ≠ ⟨t, ht⟩), V j := by
        refine iSup₂_le fun i hi ↦ ?_
        obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hi
        have hne : (⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_succ_le ht)⟩ : Fin m) ≠ ⟨t, ht⟩ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        exact (hXV s).trans
          (le_iSup₂ (f := fun j (_ : j ≠ ⟨t, ht⟩) ↦ V j)
            ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_succ_le ht)⟩ hne)
      exact (hV_indep ⟨t, ht⟩).mono_right hS_le
    obtain ⟨k, W₀, hkS, hW₀W, _, hX'_indep, hX'_ess⟩ :=
      steinitz_exchange_step hX_indep hX_ess hX_unif (hV0 ⟨t, ht⟩) hSW
    let snocFn : Fin (t + 1) → Fin n := Fin.snoc (α := fun _ ↦ Fin n) φ k
    let φ' : Fin (t + 1) ↪ Fin n :=
      ⟨snocFn, by
        intro a b hab
        cases a using Fin.lastCases with
        | last =>
          cases b using Fin.lastCases with
          | last => rfl
          | cast b' =>
            simp only [snocFn, Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact absurd (Finset.mem_map.mpr ⟨b', Finset.mem_univ b', hab.symm⟩) hkS
        | cast a' =>
          cases b using Fin.lastCases with
          | last =>
            simp only [snocFn, Fin.snoc_castSucc, Fin.snoc_last] at hab
            exact absurd (Finset.mem_map.mpr ⟨a', Finset.mem_univ a', hab⟩) hkS
          | cast b' =>
            simp only [snocFn, Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (φ.injective hab)⟩
    refine ⟨φ', Function.update X k W₀, hX'_indep, hX'_ess, fun s ↦ ?_, fun i hi ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun s' ↦ ?_) s
      · have hφlast : φ' (Fin.last t) = k :=
          Fin.snoc_last (α := fun _ ↦ Fin n) k (⇑φ)
        rw [hφlast, Function.update_self]
        exact hW₀W
      · have hne : φ s' ≠ k := fun h ↦ hkS (Finset.mem_map.mpr ⟨s', Finset.mem_univ s', h⟩)
        have hφcast : φ' s'.castSucc = φ s' :=
          Fin.snoc_castSucc (α := fun _ ↦ Fin n) k (⇑φ) s'
        rw [hφcast, Function.update_of_ne hne]
        exact hXV s'
    · have hik : i ≠ k := fun h ↦ hi (Finset.mem_map.mpr ⟨Fin.last t, Finset.mem_univ _,
        (Fin.snoc_last (α := fun _ ↦ Fin n) k (⇑φ)).trans h.symm⟩)
      have hiS : i ∉ S := by
        intro hmem
        obtain ⟨s', _, rfl⟩ := Finset.mem_map.mp hmem
        exact hi (Finset.mem_map.mpr ⟨s'.castSucc, Finset.mem_univ _,
          Fin.snoc_castSucc (α := fun _ ↦ Fin n) k (⇑φ) s'⟩)
      rw [Function.update_of_ne hik]
      exact hX_unif i hiS

/-- Uniqueness of finite right uniform dimension (Lam, Theorem 6.1). -/
theorem HasUniformDimEq.unique {n m : ℕ}
    (hn : HasUniformDimEq R M n) (hm : HasUniformDimEq R M m) : n = m := by
  have ⟨U, hU_unif, hU_indep, _⟩ := hn
  have ⟨V, hV_unif, hV_indep, _⟩ := hm
  exact le_antisymm
    (card_le_of_hasUniformDimEq hm (fun i ↦ (hU_unif i).ne_bot) hU_indep)
    (card_le_of_hasUniformDimEq hn (fun j ↦ (hV_unif j).ne_bot) hV_indep)

theorem rightUniformDim_eq_coe_iff (n : ℕ) :
    rightUniformDim R M = (n : ℕ∞) ↔ HasUniformDimEq R M n := by
  classical
  simp only [rightUniformDim]
  split_ifs with h
  · rw [Nat.cast_inj]
    exact ⟨fun heq ↦ heq ▸ Nat.find_spec h, fun hn ↦ (Nat.find_spec h).unique hn⟩
  · refine ⟨fun htop ↦ by simp at htop, fun hn ↦ absurd ⟨n, hn⟩ h⟩

theorem hasUniformDimEq_zero_iff : HasUniformDimEq R M 0 ↔ Subsingleton M := by
  refine ⟨fun ⟨U, _, _, hess⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · have hbot : (⨆ i : Fin 0, U i) = ⊥ := by simp
    rw [hbot, TauCeti.isEssential_bot_iff] at hess
    exact hess
  · refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, iSupIndep_subsingleton _, ?_⟩
    have hbot : (⨆ i : Fin 0, (Fin.elim0 i : Submodule Rᵐᵒᵖ M)) = ⊥ := by simp
    rw [hbot, TauCeti.isEssential_bot_iff]
    exact hsub

theorem rightUniformDim_eq_zero_iff : rightUniformDim R M = 0 ↔ Subsingleton M := by
  rw [← Nat.cast_zero, rightUniformDim_eq_coe_iff, hasUniformDimEq_zero_iff]

theorem isUniformModule_iff_rightUniformDim_eq_one :
    IsUniformModule R M ↔ rightUniformDim R M = 1 := by
  rw [← Nat.cast_one, rightUniformDim_eq_coe_iff]
  refine ⟨fun hM ↦ ?_, fun ⟨U, hU_unif, _, hU_ess⟩ ↦ ?_⟩
  · refine ⟨fun _ ↦ ⊤, fun _ ↦ isUniformModule_iff_top.mp hM,
      iSupIndep_subsingleton _, ?_⟩
    have htop : (⨆ _ : Fin 1, (⊤ : Submodule Rᵐᵒᵖ M)) = ⊤ := iSup_const
    rw [htop]
    exact TauCeti.isEssential_top
  · rw [isUniformModule_iff_inf_ne_bot]
    have htop : (⨆ i : Fin 1, U i) = U 0 := iSup_unique U
    rw [htop] at hU_ess
    have hntU : Nontrivial (U 0) := (hU_unif 0).nontrivial
    obtain ⟨x, hx0⟩ := exists_ne (0 : U 0)
    have hnt : Nontrivial M := ⟨⟨x.1, 0, fun h ↦ hx0 (Subtype.ext h)⟩⟩
    refine ⟨hnt, fun N₁ N₂ hN₁ hN₂ hinf ↦ ?_⟩
    have hUN₁ : U 0 ⊓ N₁ ≠ ⊥ := fun h ↦ hN₁ (TauCeti.isEssential_iff.mp hU_ess N₁ h)
    have hUN₂ : U 0 ⊓ N₂ ≠ ⊥ := fun h ↦ hN₂ (TauCeti.isEssential_iff.mp hU_ess N₂ h)
    apply (hU_unif 0).inf_ne_bot inf_le_left inf_le_left hUN₁ hUN₂
    rw [Submodule.eq_bot_iff] at hinf ⊢
    intro y ⟨⟨_, hy₁⟩, ⟨_, hy₂⟩⟩
    exact hinf y ⟨hy₁, hy₂⟩

/-- A module of finite right uniform dimension cannot contain an infinite independent family of
nonzero submodules (Lam, Proposition 6.4). -/
theorem HasUniformDimEq.not_infinite_iSupIndep {n : ℕ} (hn : HasUniformDimEq R M n) :
    ¬ ∃ U : ℕ → Submodule Rᵐᵒᵖ M, (∀ k, U k ≠ ⊥) ∧ iSupIndep U := by
  rintro ⟨U, hU0, hU_indep⟩
  have hle := card_le_of_hasUniformDimEq hn
    (fun i : Fin (n + 1) ↦ hU0 i.1) (hU_indep.comp Fin.val_injective)
  omega

private lemma iSupIndep_of_forall_lt_disjoint (U : ℕ → Submodule Rᵐᵒᵖ M)
    (hdisj : ∀ k : ℕ, Disjoint (U k) (⨆ (j) (_ : k < j), U j)) :
    iSupIndep U := by
  rw [iSupIndep_def]
  intro k
  have hrest : (⨆ (j) (_ : j ≠ k), U j) =
      (⨆ (j) (_ : j < k), U j) ⊔ (⨆ (j) (_ : k < j), U j) := by
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
      (sup_le (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun j hj ↦ ?_))
    · rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact le_sup_of_le_left (le_iSup₂ (f := fun u (_ : u < k) ↦ U u) j hlt)
      · exact le_sup_of_le_right (le_iSup₂ (f := fun u (_ : k < u) ↦ U u) j hgt)
    · exact le_iSup₂ (f := fun u (_ : u ≠ k) ↦ U u) j (Nat.ne_of_lt hj)
    · exact le_iSup₂ (f := fun u (_ : u ≠ k) ↦ U u) j (Nat.ne_of_gt hj)
  rw [hrest]
  have hlt_ind : ∀ m : ℕ, Disjoint (⨆ (j) (_ : j < m), U j) (⨆ (j) (_ : m ≤ j), U j) := by
    intro m
    induction m with
    | zero =>
      have h0 : (⨆ (j) (_ : j < 0), U j) = ⊥ := by simp
      rw [h0]
      exact disjoint_bot_left
    | succ m ih =>
      have hsplit_lt : (⨆ (j) (_ : j < m + 1), U j) = U m ⊔ (⨆ (j) (_ : j < m), U j) := by
        refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
          (sup_le (le_iSup₂ (f := fun u (_ : u < m + 1) ↦ U u) m (Nat.lt_succ_self m))
            (iSup₂_le fun j hj ↦
              le_iSup₂ (f := fun u (_ : u < m + 1) ↦ U u) j (Nat.lt_succ_of_lt hj)))
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact le_sup_of_le_right (le_iSup₂ (f := fun u (_ : u < m) ↦ U u) j hlt)
        · exact le_sup_left
      have hge_le : (⨆ (j) (_ : m + 1 ≤ j), U j) ≤ ⨆ (j) (_ : m < j), U j :=
        iSup₂_le fun j hj ↦ le_iSup₂ (f := fun u (_ : m < u) ↦ U u) j hj
      have hge_m : (⨆ (j) (_ : m + 1 ≤ j), U j) ⊔ U m ≤ ⨆ (j) (_ : m ≤ j), U j :=
        sup_le
          (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun u (_ : m ≤ u) ↦ U u) j (Nat.le_of_succ_le hj))
          (le_iSup₂ (f := fun u (_ : m ≤ u) ↦ U u) m le_rfl)
      rw [hsplit_lt, disjoint_comm, sup_comm]
      exact disjoint_sup_right_of_disjoint_sup_left_submodule
        (((hdisj m).mono_right hge_le).symm) (ih.mono_right hge_m)
  have hge_k : U k ⊔ (⨆ (j) (_ : k < j), U j) ≤ ⨆ (j) (_ : k ≤ j), U j :=
    sup_le (le_iSup₂ (f := fun u (_ : k ≤ u) ↦ U u) k le_rfl)
      (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun u (_ : k ≤ u) ↦ U u) j (Nat.le_of_lt hj))
  exact disjoint_sup_right_of_disjoint_sup_left_submodule
    (hdisj k) ((hlt_ind k).mono_right hge_k)

private lemma iSupIndep_snoc_of_disjoint {k : ℕ} {f : Fin k → Submodule Rᵐᵒᵖ M}
    (hf : iSupIndep f) {W : Submodule Rᵐᵒᵖ M} (hW : Disjoint (⨆ j, f j) W) :
    iSupIndep (Fin.snoc (α := fun _ ↦ Submodule Rᵐᵒᵖ M) f W) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    have hrest : (⨆ (j) (_ : j ≠ Fin.last k),
        Fin.snoc (α := fun _ ↦ Submodule Rᵐᵒᵖ M) f W j) = ⨆ j, f j := by
      refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup_le fun j ↦ ?_)
      · cases j using Fin.lastCases with
        | last => exact absurd rfl hj
        | cast j' =>
          rw [Fin.snoc_castSucc]
          exact le_iSup f j'
      · have hne : j.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j
        have hle := le_iSup₂ (f := fun u (_ : u ≠ Fin.last k) ↦
          Fin.snoc (α := fun _ ↦ Submodule Rᵐᵒᵖ M) f W u) j.castSucc hne
        rwa [Fin.snoc_castSucc] at hle
    rw [hrest]
    exact hW.symm
  | cast j =>
    rw [Fin.snoc_castSucc]
    have hrest : (⨆ (u) (_ : u ≠ j.castSucc),
        Fin.snoc (α := fun _ ↦ Submodule Rᵐᵒᵖ M) f W u) =
        W ⊔ ⨆ (u) (_ : u ≠ j), f u := by
      refine le_antisymm (iSup₂_le fun u hu ↦ ?_) (sup_le ?_ (iSup₂_le fun u hu ↦ ?_))
      · cases u using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          exact le_sup_left
        | cast u' =>
          rw [Fin.snoc_castSucc]
          have hu' : u' ≠ j := fun h ↦ hu (congrArg Fin.castSucc h)
          exact le_sup_of_le_right (a := W) (le_iSup₂ (f := fun v (_ : v ≠ j) ↦ f v) u' hu')
      · have hne : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        have hle := le_iSup₂ (f := fun v (_ : v ≠ j.castSucc) ↦
          Fin.snoc (α := fun _ ↦ Submodule Rᵐᵒᵖ M) f W v) (Fin.last k) hne
        rwa [Fin.snoc_last] at hle
      · have hne : u.castSucc ≠ j.castSucc := fun h ↦ hu (Fin.castSucc_inj.mp h)
        have hle := le_iSup₂ (f := fun v (_ : v ≠ j.castSucc) ↦
          Fin.snoc (α := fun _ ↦ Submodule Rᵐᵒᵖ M) f W v) u.castSucc hne
        rwa [Fin.snoc_castSucc] at hle
    rw [hrest]
    exact disjoint_sup_right_of_disjoint_sup_left_submodule
      (hf j)
      (hW.symm.mono_right (sup_le (le_iSup f j) (iSup₂_le fun u _ ↦ le_iSup f u)))

private structure UniformIndepTuple (k : ℕ) where
  sub : Fin k → Submodule Rᵐᵒᵖ M
  unif : ∀ i, IsUniformSubmodule (sub i)
  indep : iSupIndep sub

private noncomputable def stepUniformIndepTuple
    (hnot : ¬ ∃ n : ℕ, HasUniformDimEq R M n)
    (hunif : ∀ P : Submodule Rᵐᵒᵖ M, P ≠ ⊥ → ∃ U ≤ P, IsUniformSubmodule U)
    (k : ℕ) (d : UniformIndepTuple (R := R) (M := M) k) :
    UniformIndepTuple (R := R) (M := M) (k + 1) := by
  classical
  have hnot_ess : ¬ TauCeti.IsEssential (⨆ i, d.sub i) := fun hess ↦
    hnot ⟨k, d.sub, d.unif, d.indep, hess⟩
  have hexK : ∃ K : Submodule Rᵐᵒᵖ M, (⨆ i, d.sub i) ⊓ K = ⊥ ∧ K ≠ ⊥ := by
    by_contra hall
    push Not at hall
    exact hnot_ess (TauCeti.isEssential_iff.mpr fun K hK ↦ hall K hK)
  let K := Classical.choose hexK
  have hK : (⨆ i, d.sub i) ⊓ K = ⊥ ∧ K ≠ ⊥ := Classical.choose_spec hexK
  have hexU := hunif K hK.2
  let U := Classical.choose hexU
  have hU : U ≤ K ∧ IsUniformSubmodule U := Classical.choose_spec hexU
  have hdisj : Disjoint (⨆ i, d.sub i) U := disjoint_iff.mpr
    (le_bot_iff.mp ((inf_le_inf_left (⨆ i, d.sub i) hU.1).trans hK.1.le))
  refine ⟨Fin.snoc (α := fun _ ↦ Submodule Rᵐᵒᵖ M) d.sub U, fun i ↦ ?_,
    iSupIndep_snoc_of_disjoint d.indep hdisj⟩
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact hU.2
  | cast j =>
    rw [Fin.snoc_castSucc]
    exact d.unif j

private noncomputable def uniformIndepSeq
    (hnot : ¬ ∃ n : ℕ, HasUniformDimEq R M n)
    (hunif : ∀ P : Submodule Rᵐᵒᵖ M, P ≠ ⊥ → ∃ U ≤ P, IsUniformSubmodule U) :
    ∀ k : ℕ, UniformIndepTuple (R := R) (M := M) k
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, iSupIndep_subsingleton _⟩
  | k + 1 => stepUniformIndepTuple hnot hunif k (uniformIndepSeq hnot hunif k)

private lemma uniformIndepSeq_agree
    (hnot : ¬ ∃ n : ℕ, HasUniformDimEq R M n)
    (hunif : ∀ P : Submodule Rᵐᵒᵖ M, P ≠ ⊥ → ∃ U ≤ P, IsUniformSubmodule U)
    (k m : ℕ) (hkm : k ≤ m) (i : Fin k) :
    (uniformIndepSeq hnot hunif m).sub ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ =
      (uniformIndepSeq hnot hunif k).sub i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : i.1 < k + d := Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k d)
    have heq : (⟨i.1, Nat.lt_succ_of_lt hlt⟩ : Fin (k + d + 1)) =
        (⟨i.1, hlt⟩ : Fin (k + d)).castSucc := rfl
    rw [heq]
    change Fin.snoc (α := fun _ ↦ Submodule Rᵐᵒᵖ M) (uniformIndepSeq hnot hunif (k + d)).sub _
      (⟨i.1, hlt⟩ : Fin (k + d)).castSucc = (uniformIndepSeq hnot hunif k).sub i
    rw [Fin.snoc_castSucc, ih (Nat.le_add_right k d)]

private noncomputable def uniformIndepTailSup
    (hnot : ¬ ∃ n : ℕ, HasUniformDimEq R M n)
    (hunif : ∀ P : Submodule Rᵐᵒᵖ M, P ≠ ⊥ → ∃ U ≤ P, IsUniformSubmodule U)
    (k N : ℕ) : Submodule Rᵐᵒᵖ M :=
  ⨆ (j < N) (_ : k < j), (uniformIndepSeq hnot hunif (j + 1)).sub (Fin.last j)

private lemma uniformIndepTailSup_mono
    (hnot : ¬ ∃ n : ℕ, HasUniformDimEq R M n)
    (hunif : ∀ P : Submodule Rᵐᵒᵖ M, P ≠ ⊥ → ∃ U ≤ P, IsUniformSubmodule U)
    (k : ℕ) : Monotone (uniformIndepTailSup hnot hunif k) := by
  intro a b hab
  unfold uniformIndepTailSup
  refine iSup₂_le fun j hj ↦ iSup_le fun hkj ↦ ?_
  refine le_trans (le_iSup (fun _ : k < j ↦
    (uniformIndepSeq hnot hunif (j + 1)).sub (Fin.last j)) hkj) ?_
  refine le_trans (le_iSup (fun _ : j < b ↦
    ⨆ (_ : k < j), (uniformIndepSeq hnot hunif (j + 1)).sub (Fin.last j))
    (Nat.lt_of_lt_of_le hj hab)) ?_
  exact le_iSup (fun u ↦ ⨆ (_ : u < b) (_ : k < u),
    (uniformIndepSeq hnot hunif (u + 1)).sub (Fin.last u)) j

private lemma exists_infinite_iSupIndep_of_forall_exists_uniform
    (hnot : ¬ ∃ n : ℕ, HasUniformDimEq R M n)
    (hunif : ∀ P : Submodule Rᵐᵒᵖ M, P ≠ ⊥ → ∃ U ≤ P, IsUniformSubmodule U) :
    ∃ U : ℕ → Submodule Rᵐᵒᵖ M, (∀ k, U k ≠ ⊥) ∧ iSupIndep U := by
  let U : ℕ → Submodule Rᵐᵒᵖ M := fun k ↦ (uniformIndepSeq hnot hunif (k + 1)).sub (Fin.last k)
  refine ⟨U, fun k ↦ ((uniformIndepSeq hnot hunif (k + 1)).unif (Fin.last k)).ne_bot,
    iSupIndep_of_forall_lt_disjoint U fun k ↦ ?_⟩
  have hsup_eq : (⨆ (j) (_ : k < j), U j) = ⨆ N : ℕ, uniformIndepTailSup hnot hunif k N := by
    refine le_antisymm (iSup₂_le fun j hkj ↦ ?_)
      (iSup_le fun N ↦ iSup₂_le fun j _ ↦ iSup_le fun hkj ↦ ?_)
    · have hle1 : U j ≤ uniformIndepTailSup hnot hunif k (j + 1) := by
        unfold uniformIndepTailSup
        refine le_trans (le_iSup (fun _ : k < j ↦
          (uniformIndepSeq hnot hunif (j + 1)).sub (Fin.last j)) hkj) ?_
        refine le_trans (le_iSup (fun _ : j < j + 1 ↦
          ⨆ (_ : k < j), (uniformIndepSeq hnot hunif (j + 1)).sub (Fin.last j))
          (Nat.lt_succ_self j)) ?_
        exact le_iSup (fun u ↦ ⨆ (_ : u < j + 1) (_ : k < u),
          (uniformIndepSeq hnot hunif (u + 1)).sub (Fin.last u)) j
      exact hle1.trans (le_iSup (uniformIndepTailSup hnot hunif k) (j + 1))
    · refine le_trans (le_iSup (fun _ : k < j ↦ U j) hkj) ?_
      exact le_iSup (fun u ↦ ⨆ (_ : k < u), U u) j
  rw [hsup_eq, disjoint_iff, Submodule.eq_bot_iff]
  intro x ⟨hxk, hxp⟩
  obtain ⟨N, hxN⟩ :=
    (Submodule.mem_iSup_of_directed (uniformIndepTailSup hnot hunif k)
      (uniformIndepTailSup_mono hnot hunif k).directed_le).mp hxp
  let M₀ := max (k + 1) N
  have hkM : k < M₀ := by omega
  have hU_eq : ∀ (j : ℕ) (hj : j < M₀), U j = (uniformIndepSeq hnot hunif M₀).sub ⟨j, hj⟩ :=
    fun j hj ↦ (uniformIndepSeq_agree hnot hunif (j + 1) M₀ hj (Fin.last j)).symm
  have hxM : x ∈ ⨆ (u : Fin M₀) (_ : u ≠ ⟨k, hkM⟩), (uniformIndepSeq hnot hunif M₀).sub u := by
    have hle : uniformIndepTailSup hnot hunif k N ≤
        ⨆ (u : Fin M₀) (_ : u ≠ ⟨k, hkM⟩), (uniformIndepSeq hnot hunif M₀).sub u := by
      refine iSup₂_le fun j hj ↦ iSup_le fun hkj ↦ ?_
      have hjM : j < M₀ := by omega
      change U j ≤ _
      rw [hU_eq j hjM]
      have hne : (⟨j, hjM⟩ : Fin M₀) ≠ ⟨k, hkM⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      refine le_trans (le_iSup (fun _ : (⟨j, hjM⟩ : Fin M₀) ≠ ⟨k, hkM⟩ ↦
        (uniformIndepSeq hnot hunif M₀).sub ⟨j, hjM⟩) hne) ?_
      exact le_iSup (fun u : Fin M₀ ↦ ⨆ (_ : u ≠ ⟨k, hkM⟩),
        (uniformIndepSeq hnot hunif M₀).sub u) ⟨j, hjM⟩
    exact hle hxN
  rw [hU_eq k hkM] at hxk
  exact (Submodule.eq_bot_iff _).mp
    (disjoint_iff.mp ((uniformIndepSeq hnot hunif M₀).indep ⟨k, hkM⟩)) x ⟨hxk, hxM⟩

private lemma exists_infinite_iSupIndep_of_no_uniform
    (hunif : ¬ ∀ P : Submodule Rᵐᵒᵖ M, P ≠ ⊥ → ∃ U ≤ P, IsUniformSubmodule U) :
    ∃ U : ℕ → Submodule Rᵐᵒᵖ M, (∀ k, U k ≠ ⊥) ∧ iSupIndep U := by
  classical
  push Not at hunif
  obtain ⟨P₀, hP₀0, hP₀_not_unif⟩ := hunif
  have hsplit : ∀ Q : Submodule Rᵐᵒᵖ M, Q ≤ P₀ → Q ≠ ⊥ →
      ∃ A B : Submodule Rᵐᵒᵖ M, A ≤ Q ∧ B ≤ Q ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧ Disjoint A B := by
    intro Q hQP hQ0
    have hnotU : ¬ IsUniformSubmodule Q := hP₀_not_unif Q hQP
    rw [isUniformSubmodule_iff, not_and_or] at hnotU
    rcases hnotU with hnt | hinf
    · exact absurd (Submodule.nontrivial_iff_ne_bot.mpr hQ0) hnt
    · push Not at hinf
      obtain ⟨A, B, hAQ, hBQ, hA0, hB0, hab⟩ := hinf
      exact ⟨A, B, hAQ, hBQ, hA0, hB0, disjoint_iff.mpr hab⟩
  let State := { Q : Submodule Rᵐᵒᵖ M // Q ≤ P₀ ∧ Q ≠ ⊥ }
  let stepState (s : State) : Submodule Rᵐᵒᵖ M × State :=
    let h := hsplit s.1 s.2.1 s.2.2
    let A := Classical.choose h
    let hA := Classical.choose_spec h
    let B := Classical.choose hA
    let hB := Classical.choose_spec hA
    ⟨A, ⟨B, hB.2.1.trans s.2.1, hB.2.2.2.1⟩⟩
  let st : ℕ → State := Nat.rec ⟨P₀, le_rfl, hP₀0⟩ (fun _ s ↦ (stepState s).2)
  let U : ℕ → Submodule Rᵐᵒᵖ M := fun k ↦ (stepState (st k)).1
  have hst_spec : ∀ k : ℕ, U k ≤ (st k).1 ∧ (st (k + 1)).1 ≤ (st k).1 ∧
      U k ≠ ⊥ ∧ Disjoint (U k) (st (k + 1)).1 := by
    intro k
    dsimp only [U, st, stepState]
    set h := hsplit (st k).1 (st k).2.1 (st k).2.2
    set A := Classical.choose h
    have hA := Classical.choose_spec h
    set B := Classical.choose hA
    have hB := Classical.choose_spec hA
    exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.2⟩
  have hst_mono : ∀ {a b : ℕ}, a ≤ b → (st b).1 ≤ (st a).1 := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hst_spec (a + d)).2.1.trans (ih (Nat.le_add_right a d))
  refine ⟨U, fun k ↦ (hst_spec k).2.2.1, iSupIndep_of_forall_lt_disjoint U fun k ↦ ?_⟩
  refine (hst_spec k).2.2.2.mono_right (iSup₂_le fun j hj ↦ ?_)
  exact (hst_spec j).1.trans (hst_mono (Nat.succ_le_of_lt hj))

/-- Lam, Proposition 6.4: `M_R` has infinite right uniform dimension iff `M_R` contains an
infinite independent family of nonzero submodules. -/
theorem rightUniformDim_eq_top_iff :
    rightUniformDim R M = ⊤ ↔ ∃ U : ℕ → Submodule Rᵐᵒᵖ M, (∀ k, U k ≠ ⊥) ∧ iSupIndep U := by
  classical
  refine ⟨fun htop ↦ ?_, fun hinf ↦ ?_⟩
  · have hnot : ¬ ∃ n : ℕ, HasUniformDimEq R M n := by
      rintro ⟨n, hn⟩
      rw [(rightUniformDim_eq_coe_iff n).mpr hn] at htop
      simp at htop
    by_cases hunif : ∀ P : Submodule Rᵐᵒᵖ M, P ≠ ⊥ → ∃ U ≤ P, IsUniformSubmodule U
    · exact exists_infinite_iSupIndep_of_forall_exists_uniform hnot hunif
    · exact exists_infinite_iSupIndep_of_no_uniform hunif
  · simp only [rightUniformDim]
    split_ifs with h
    · obtain ⟨n, hn⟩ := h
      exact absurd hinf hn.not_infinite_iSupIndep
    · rfl

section InversePolyUniformDim

variable (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
  (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)

/-- Theorem 3.3 (`\label{theoremuniform}`): if `M_R` is completely `(σ, δ)`-compatible, then
`M[x^{-1}]_A` and `M_R` have the same right uniform dimension. -/
theorem rightUniformDim_inversePolyModule
    (hM : IsCompletelyCompatible σ δ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
    rightUniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) = rightUniformDim R M := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := InversePolyModule.moduleOpSkewOre (M := M) σ δ hδ hcompat
  by_cases hfin : ∃ n : ℕ, HasUniformDimEq R M n
  · obtain ⟨n, U, hU_unif, hU_indep, hU_ess⟩ := hfin
    have hM_eq : rightUniformDim R M = (n : ℕ∞) :=
      (rightUniformDim_eq_coe_iff n).mpr ⟨U, hU_unif, hU_indep, hU_ess⟩
    have hInv_has : HasUniformDimEq (SkewOrePoly R σ δ) (InversePolyModule R M) n := by
      refine ⟨fun i ↦ InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat (U i),
        fun i ↦ uniform_inversePolySubmodule σ δ hδ hcompat (hU_unif i),
        (InversePolyModule.iSupIndep_inversePolySubmodule_iff σ δ hδ hcompat U : _ ↔ _).mpr
          hU_indep, ?_⟩
      rw [InversePolyModule.iSup_inversePolySubmodule]
      exact essential_inversePolySubmodule σ δ hδ hcompat hM hU_ess
    have hInv_eq :
        rightUniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) = (n : ℕ∞) :=
      (rightUniformDim_eq_coe_iff n).mpr hInv_has
    rw [hInv_eq, hM_eq]
  · have hM_top : rightUniformDim R M = ⊤ := by
      classical
      simp [rightUniformDim, hfin]
    obtain ⟨U, hU0, hU_indep⟩ := rightUniformDim_eq_top_iff.mp hM_top
    have hInv_top : rightUniformDim (SkewOrePoly R σ δ) (InversePolyModule R M) = ⊤ := by
      rw [rightUniformDim_eq_top_iff]
      refine ⟨fun k ↦ InversePolyModule.inversePolySubmodule (M := M) σ δ hδ hcompat (U k),
        fun k ↦ mt (InversePolyModule.inversePolySubmodule_eq_bot_iff σ δ hδ hcompat (U k) :
          _ ↔ _).mp (hU0 k),
        (InversePolyModule.iSupIndep_inversePolySubmodule_iff σ δ hδ hcompat U : _ ↔ _).mpr
          hU_indep⟩
    rw [hInv_top, hM_top]

end InversePolyUniformDim

end UniformDim

end Papers.arxiv_2408_07073
