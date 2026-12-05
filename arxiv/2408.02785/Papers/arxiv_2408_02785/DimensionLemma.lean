module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Splitting of homotopy
   idempotents revisited", arXiv:2408.02785 (v1), https://arxiv.org/abs/2408.02785v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cellular.DimensionBound
public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CWComplex

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane

/-!
# Homological Dimension Bound for Free Abelian Fundamental Groups

This module formalizes the homological dimension bound in Section 5 (`\label{DimensionLemma}`,
`main.tex` lines 373–387) of Jerzy Dydak, *Splitting of homotopy idempotents revisited*,
`arXiv:2408.02785v1`, together with a self-contained elementary chain-complex proof resolving the
question posed immediately afterwards (`main.tex` lines 389–391) without appealing to spectral
sequences.

Given a connected Hausdorff CW complex $K$ with $\pi_1(K, x_0) \cong \mathbb{Z}^n$ whose deck
transformations act trivially on a nonzero element $x \ne 0$ of the top non-vanishing homology
group $H_r(\tilde K; \mathbb{Z})$ of the universal cover $\tilde K$, we iterate an elementary
degree-shifting short exact sequence $0 \to D \xrightarrow{\tau - 1} D \xrightarrow{\pi} D' \to 0$
along the $n$ coordinates of $\mathbb{Z}^n$ on the free $\mathbb{Z}[\mathbb{Z}^n]$-cellular chain
complex of $\tilde K$ to construct a non-boundary $(n + r)$-cycle on $K$, proving both
`Nontrivial H_{n+r}(K; ℤ)` and `((n + r : ℕ) : WithBot ℕ∞) ≤ RelCWComplex.cellDim (univ : Set K)`.
All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_02785.coveringDeckHomologyMap`,
  `Papers.arxiv_2408_02785.deckHomologyMap`: singular homology endomorphisms induced by
  continuous deck transformations on a covering space and on `TauCeti.UniversalCover x₀`.
- `Papers.arxiv_2408_02785.chainShiftStep`: elementary degree-shifting lemma for a degreewise
  short exact sequence $0 \to K \xrightarrow{\tau - 1} K \xrightarrow{\pi} K' \to 0$ of chain
  complexes of $R$-modules, resolving the spectral-sequence-free question in Section 5.
- `Papers.arxiv_2408_02785.dimensionLemma_covering`: quotient-covering homological dimension
  bound for any Hausdorff CW complex with free abelian deck group `Fin n → ℤ`.
- `Papers.arxiv_2408_02785.dimensionLemma_nat`,
  `Papers.arxiv_2408_02785.dimensionLemma`,
  `Papers.arxiv_2408_02785.dimensionLemma_connected`,
  `Papers.arxiv_2408_02785.dimensionLemma_typeZero`: universal-cover homological nontriviality
  and CW cellular dimension lower bound `n + r ≤ cellDim K` across arbitrary universes (`ULift ℤ`,
  any `CommRing R`, `[ConnectedSpace K]`, and `Type 0` integral coefficients `ℤ`).
- `Papers.arxiv_2408_02785.dimensionLemma_circle_witness`: non-vacuity witness on `Sphere1`
  ($n = 1$, $r = 0$, $\dim S^1 = 1 \ge 1 + 0$).

## Source correspondence

- `\label{DimensionLemma}` (`main.tex` lines 373–387):
  `Papers.arxiv_2408_02785.dimensionLemma`,
  `Papers.arxiv_2408_02785.dimensionLemma_connected`,
  `Papers.arxiv_2408_02785.dimensionLemma_typeZero`,
  `Papers.arxiv_2408_02785.dimensionLemma_nat`,
  `Papers.arxiv_2408_02785.dimensionLemma_covering`.
- Elementary spectral-sequence-free question (`main.tex` lines 389–391):
  `Papers.arxiv_2408_02785.chainShiftStep`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02785

open AlgebraicTopology CategoryTheory HomologicalComplex Limits Set Topology
open Topology.RelCWComplex
open scoped Topology.CWComplex

universe u

/-! ### Step 1: Elementary Single-Step Dimension Shift on Additive Chain Complexes -/

/-- Cycle predicate at degree `r` on a `ℕ`-graded chain complex of abelian groups, avoiding `ℕ`
subtraction at degree `0`. -/
private def IsAddCycle {D : ℕ → Type*} [∀ q, AddCommGroup (D q)]
    (d : ∀ q, D (q + 1) →+ D q) : ∀ r : ℕ, D r → Prop
  | 0, _ => True
  | m + 1, z => d m z = 0

/-- Elementary single-step homological dimension shift along a short exact sequence
`0 → D --(τ - id)--> D --π--> D' → 0` of additive chain complexes intertwined with a family `H`
of commuting chain endomorphisms. -/
private theorem addChainShiftStep
    {D : ℕ → Type*} [∀ q, AddCommGroup (D q)]
    {D' : ℕ → Type*} [∀ q, AddCommGroup (D' q)]
    (d : ∀ q, D (q + 1) →+ D q) (hd : ∀ q (x : D (q + 2)), d q (d (q + 1) x) = 0)
    (d' : ∀ q, D' (q + 1) →+ D' q)
    (τ : ∀ q, D q →+ D q) (hτ_d : ∀ q (x : D (q + 1)), d q (τ (q + 1) x) = τ q (d q x))
    (π : ∀ q, D q →+ D' q) (hπ_surj : ∀ q, Function.Surjective (π q))
    (hπ_d : ∀ q (x : D (q + 1)), d' q (π (q + 1) x) = π q (d q x))
    (hτ_inj : ∀ q (x : D q), τ q x - x = 0 → x = 0)
    (hπ_ker : ∀ q (x : D q), π q x = 0 ↔ ∃ y : D q, τ q y - y = x)
    {H : Type*} (α : H → ∀ q, D q →+ D q) (α' : H → ∀ q, D' q →+ D' q)
    (hα_d : ∀ (h : H) q (x : D (q + 1)), d q (α h (q + 1) x) = α h q (d q x))
    (hα_τ : ∀ (h : H) q (x : D q), α h q (τ q x) = τ q (α h q x))
    (hπ_α : ∀ (h : H) q (x : D q), π q (α h q x) = α' h q (π q x))
    {r : ℕ}
    (hacyc : ∀ m : ℕ, r < m + 1 → ∀ x : D (m + 1), d m x = 0 → ∃ y : D (m + 2), d (m + 1) y = x)
    {z : D r} (hz_not_bdry : ∀ b : D (r + 1), d r b ≠ z)
    {w : D (r + 1)} (hw : d r w = τ r z - z)
    (hα_z : ∀ h : H, ∃ b : D (r + 1), d r b = α h r z - z) :
    (∀ m : ℕ, r + 1 < m + 1 → ∀ x' : D' (m + 1), d' m x' = 0 →
      ∃ y' : D' (m + 2), d' (m + 1) y' = x') ∧
      IsAddCycle d' (r + 1) (π (r + 1) w) ∧
      (∀ b' : D' (r + 2), d' (r + 1) b' ≠ π (r + 1) w) ∧
      (∀ h : H, ∃ c' : D' (r + 2),
        d' (r + 1) c' = α' h (r + 1) (π (r + 1) w) - π (r + 1) w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm x' hx'
    cases m with
    | zero => omega
    | succ k =>
      obtain ⟨x, rfl⟩ := hπ_surj (k + 2) x'
      have hπdx : π (k + 1) (d (k + 1) x) = 0 := by rw [← hπ_d]; exact hx'
      obtain ⟨u, hu⟩ := (hπ_ker (k + 1) (d (k + 1) x)).mp hπdx
      have hdu : d k u = 0 :=
        hτ_inj k (d k u) (by rw [← hτ_d, ← map_sub, hu, hd])
      obtain ⟨v, hv⟩ := hacyc k (by omega) u hdu
      have hdx₁ : d (k + 1) (x - (τ (k + 2) v - v)) = 0 := by
        rw [map_sub, map_sub, hτ_d, hv, hu, sub_self]
      obtain ⟨y, hy⟩ := hacyc (k + 1) (by omega) _ hdx₁
      refine ⟨π (k + 3) y, ?_⟩
      rw [hπ_d, hy, map_sub, (hπ_ker (k + 2) _).mpr ⟨v, rfl⟩, sub_zero]
  · change d' r (π (r + 1) w) = 0
    rw [hπ_d, hw]
    exact (hπ_ker r _).mpr ⟨z, rfl⟩
  · intro b' hb'
    obtain ⟨b, rfl⟩ := hπ_surj (r + 2) b'
    have hker : π (r + 1) (w - d (r + 1) b) = 0 := by
      rw [map_sub, ← hπ_d, hb', sub_self]
    obtain ⟨u, hu⟩ := (hπ_ker (r + 1) _).mp hker
    have hdu := congrArg (d r) hu
    rw [map_sub, map_sub, hτ_d, hd, sub_zero, hw] at hdu
    have hdiff : τ r (z - d r u) - (z - d r u) = 0 := by
      rw [map_sub, sub_sub_sub_comm, hdu, sub_self]
    exact hz_not_bdry u (sub_eq_zero.mp (hτ_inj r _ hdiff)).symm
  · intro h
    obtain ⟨b, hb⟩ := hα_z h
    let v : D (r + 1) := (α h (r + 1) w - w) - (τ (r + 1) b - b)
    have hdv : d r v = 0 := by
      simp only [v, map_sub, hα_d, hτ_d, hw, hb, hα_τ]
      abel
    obtain ⟨c, hc⟩ := hacyc r (Nat.lt_succ_self r) v hdv
    refine ⟨π (r + 2) c, ?_⟩
    rw [hπ_d, hc, map_sub, map_sub, hπ_α, (hπ_ker (r + 1) _).mpr ⟨b, rfl⟩, sub_zero]

/-! ### ModuleCat Chain-Complex Cycle/Boundary API and Elementary Degree-Shifting Lemma -/

section ModuleCatChainBridge

variable {R : Type u} [CommRing R]

private lemma exact_d_of_isZero_homology (K : ChainComplex (ModuleCat.{u} R) ℕ) (m : ℕ)
    (hzero : IsZero (K.homology (m + 1))) (x : K.X (m + 1)) (hx : K.d (m + 1) m x = 0) :
    ∃ y : K.X (m + 2), K.d (m + 2) (m + 1) y = x := by
  have hex : K.ExactAt (m + 1) := (K.exactAt_iff_isZero_homology (m + 1)).mpr hzero
  have hsc : (K.sc' (m + 2) (m + 1) m).Exact :=
    (K.exactAt_iff' (m + 2) (m + 1) m ((ComplexShape.down ℕ).prev_eq' rfl)
      ((ComplexShape.down ℕ).next_eq' rfl)).mp hex
  exact (ShortComplex.moduleCat_exact_iff (K.sc' (m + 2) (m + 1) m)).mp hsc x hx

private lemma isZero_homology_of_exact_d (K : ChainComplex (ModuleCat.{u} R) ℕ) (m : ℕ)
    (h : ∀ x : K.X (m + 1), K.d (m + 1) m x = 0 → ∃ y : K.X (m + 2), K.d (m + 2) (m + 1) y = x) :
    IsZero (K.homology (m + 1)) := by
  have hsc : (K.sc' (m + 2) (m + 1) m).Exact :=
    (ShortComplex.moduleCat_exact_iff (K.sc' (m + 2) (m + 1) m)).mpr h
  exact (K.exactAt_iff_isZero_homology (m + 1)).mp
    ((K.exactAt_iff' (m + 2) (m + 1) m ((ComplexShape.down ℕ).prev_eq' rfl)
      ((ComplexShape.down ℕ).next_eq' rfl)).mpr hsc)

private lemma d_eqToHom_prev {K : ChainComplex (ModuleCat.{u} R) ℕ} {i i' r : ℕ} (h : i = i')
    (w : K.X i) : K.d i' r (eqToHom (congrArg K.X h) w) = K.d i r w := by
  subst h
  simp

private lemma homologyπ_eq_zero_iff_mem_range_d (K : ChainComplex (ModuleCat.{u} R) ℕ) (r : ℕ)
    (c : K.cycles r) :
    K.homologyπ r c = 0 ↔ ∃ w : K.X (r + 1), K.d (r + 1) r w = K.iCycles r c := by
  constructor
  · intro hc
    let S := K.sc r
    have hπS : S.homologyπ c = 0 := hc
    have hmk : S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom c) = 0 := by
      have h1 := ShortComplex.π_moduleCatCyclesIso_hom_apply S c
      rw [hπS, map_zero] at h1
      exact h1.symm
    let y : ↥(LinearMap.ker S.g.hom) := S.moduleCatCyclesIso.hom c
    have hy0 : (LinearMap.range S.moduleCatToCycles).mkQ y = 0 := hmk
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hy0
    obtain ⟨w₀, hw₀⟩ := hy0
    have hwval : K.d ((ComplexShape.down ℕ).prev r) r w₀ = K.iCycles r c := by
      have h1 : (S.moduleCatToCycles w₀).1 = y.1 := congrArg Subtype.val hw₀
      have h2 : y.1 = S.iCycles c := ShortComplex.moduleCatCyclesIso_hom_i_apply S c
      exact h1.trans h2
    have hprev : (ComplexShape.down ℕ).prev r = r + 1 := (ComplexShape.down ℕ).prev_eq' rfl
    exact ⟨eqToHom (congrArg K.X hprev) w₀, (d_eqToHom_prev hprev w₀).trans hwval⟩
  · rintro ⟨w, hw⟩
    have h1 : K.iCycles r (K.toCycles (r + 1) r w) = K.iCycles r c := by
      have hti := congrArg (fun f ↦ f w) (K.toCycles_i (r + 1) r)
      simpa only [ModuleCat.comp_apply] using hti.trans hw
    have h2 : K.toCycles (r + 1) r w = c :=
      ((ModuleCat.mono_iff_injective (K.iCycles r)).mp inferInstance) h1
    rw [← h2, ← ModuleCat.comp_apply, K.toCycles_comp_homologyπ]
    rfl

private lemma exists_cycle_of_homology_class (K : ChainComplex (ModuleCat.{u} R) ℕ) {r : ℕ}
    {x : K.homology r} (hx_ne : x ≠ 0) :
    ∃ c : K.cycles r,
      K.homologyπ r c = x ∧
      IsAddCycle (D := fun q ↦ K.X q) (fun q ↦ (K.d (q + 1) q).hom.toAddMonoidHom) r
        (K.iCycles r c) ∧
      (∀ b : K.X (r + 1), K.d (r + 1) r b ≠ K.iCycles r c) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ r)).mp inferInstance x
  refine ⟨c, rfl, ?_, ?_⟩
  · cases r with
    | zero => trivial
    | succ m =>
      change K.d (m + 1) m (K.iCycles (m + 1) c) = 0
      rw [← ModuleCat.comp_apply, K.iCycles_d]
      rfl
  · intro b hb
    exact hx_ne ((homologyπ_eq_zero_iff_mem_range_d K r c).mpr ⟨b, hb⟩)

private lemma homology_class_of_cycle (K : ChainComplex (ModuleCat.{u} R) ℕ) {r : ℕ}
    (z : K.X r)
    (hz_cyc : IsAddCycle (D := fun q ↦ K.X q) (fun q ↦ (K.d (q + 1) q).hom.toAddMonoidHom) r z)
    (hz_not_bdry : ∀ b : K.X (r + 1), K.d (r + 1) r b ≠ z) :
    ∃ c : K.cycles r, K.iCycles r c = z ∧ K.homologyπ r c ≠ 0 := by
  have hdz : (K.sc r).g z = 0 := by
    change K.d r ((ComplexShape.down ℕ).next r) z = 0
    cases r with
    | zero =>
      rw [K.shape 0 _ (by simp)]
      rfl
    | succ m =>
      have hnext : (ComplexShape.down ℕ).next (m + 1) = m :=
        (ComplexShape.down ℕ).next_eq' rfl
      rw [hnext]
      exact hz_cyc
  let c : K.cycles r := (K.sc r).moduleCatCyclesIso.inv ⟨z, hdz⟩
  have hic : K.iCycles r c = z := by
    change (K.sc r).iCycles ((K.sc r).moduleCatCyclesIso.inv ⟨z, hdz⟩) = z
    exact ShortComplex.moduleCatCyclesIso_inv_iCycles_apply (K.sc r) ⟨z, hdz⟩
  refine ⟨c, hic, fun h0 ↦ ?_⟩
  obtain ⟨b, hb⟩ := (homologyπ_eq_zero_iff_mem_range_d K r c).mp h0
  exact hz_not_bdry b (hb.trans hic)

/-- **Elementary homological dimension shift for chain complexes**: given a degreewise short exact
sequence `0 → K --(τ - 𝟙 K)--> K --π--> K' → 0` of chain complexes of `R`-modules intertwined with
families `α`, `α'` of chain endomorphisms such that `α h` commutes with `τ`, if `H_q(K) = 0` for
all `q > r` and `x ∈ H_r(K)` is a nonzero homology class fixed by `τ_*` and every `(α h)_*`, then
`H_q(K') = 0` for all `q > r + 1` and `H_{r+1}(K')` contains a nonzero homology class `x' ≠ 0`
fixed by every `(α' h)_*`. -/
theorem chainShiftStep {K K' : ChainComplex (ModuleCat.{u} R) ℕ}
    (τ : K ⟶ K) (π : K ⟶ K')
    (hπ_surj : ∀ q, Function.Surjective (π.f q))
    (hτ_inj : ∀ q (x : K.X q), τ.f q x - x = 0 → x = 0)
    (hπ_ker : ∀ q (x : K.X q), π.f q x = 0 ↔ ∃ y : K.X q, τ.f q y - y = x)
    {H : Type*} (α : H → (K ⟶ K)) (α' : H → (K' ⟶ K'))
    (hα_τ : ∀ (h : H) q, (α h).f q ≫ τ.f q = τ.f q ≫ (α h).f q)
    (hπ_α : ∀ (h : H) q, (α h).f q ≫ π.f q = π.f q ≫ (α' h).f q)
    {r : ℕ} (hvanish : ∀ q > r, IsZero (K.homology q))
    {x : K.homology r} (hx_ne : x ≠ 0)
    (hτ_x : HomologicalComplex.homologyMap τ r x = x)
    (hα_x : ∀ h : H, HomologicalComplex.homologyMap (α h) r x = x) :
    (∀ q > r + 1, IsZero (K'.homology q)) ∧
      ∃ x' : K'.homology (r + 1),
        x' ≠ 0 ∧ ∀ h : H, HomologicalComplex.homologyMap (α' h) (r + 1) x' = x' := by
  obtain ⟨c, rfl, hz_cyc, hz_not_bdry⟩ := exists_cycle_of_homology_class K hx_ne
  have hτ_bdry : ∃ w : K.X (r + 1), K.d (r + 1) r w = τ.f r (K.iCycles r c) - K.iCycles r c := by
    have h0 : K.homologyπ r (HomologicalComplex.cyclesMap τ r c - c) = 0 := by
      rw [map_sub, ← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality,
        ModuleCat.comp_apply, hτ_x, sub_self]
    obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff_mem_range_d K r _).mp h0
    refine ⟨w, hw.trans ?_⟩
    rw [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  obtain ⟨w, hw⟩ := hτ_bdry
  have hα_bdry : ∀ h : H,
      ∃ b : K.X (r + 1), K.d (r + 1) r b = (α h).f r (K.iCycles r c) - K.iCycles r c := by
    intro h
    have h0 : K.homologyπ r (HomologicalComplex.cyclesMap (α h) r c - c) = 0 := by
      rw [map_sub, ← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality,
        ModuleCat.comp_apply, hα_x h, sub_self]
    obtain ⟨b, hb⟩ := (homologyπ_eq_zero_iff_mem_range_d K r _).mp h0
    refine ⟨b, hb.trans ?_⟩
    rw [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  have hstep := addChainShiftStep
    (D := fun q ↦ K.X q) (D' := fun q ↦ K'.X q)
    (d := fun q ↦ (K.d (q + 1) q).hom.toAddMonoidHom)
    (hd := fun q y ↦ by
      change (K.d (q + 2) (q + 1) ≫ K.d (q + 1) q) y = 0
      rw [K.d_comp_d]; rfl)
    (d' := fun q ↦ (K'.d (q + 1) q).hom.toAddMonoidHom)
    (τ := fun q ↦ (τ.f q).hom.toAddMonoidHom)
    (hτ_d := fun q y ↦ by
      change (τ.f (q + 1) ≫ K.d (q + 1) q) y = (K.d (q + 1) q ≫ τ.f q) y
      rw [τ.comm])
    (π := fun q ↦ (π.f q).hom.toAddMonoidHom)
    (hπ_surj := hπ_surj)
    (hπ_d := fun q y ↦ by
      change (π.f (q + 1) ≫ K'.d (q + 1) q) y = (K.d (q + 1) q ≫ π.f q) y
      rw [π.comm])
    (hτ_inj := hτ_inj)
    (hπ_ker := hπ_ker)
    (α := fun h q ↦ ((α h).f q).hom.toAddMonoidHom)
    (α' := fun h q ↦ ((α' h).f q).hom.toAddMonoidHom)
    (hα_d := fun h q y ↦ by
      change ((α h).f (q + 1) ≫ K.d (q + 1) q) y = (K.d (q + 1) q ≫ (α h).f q) y
      rw [(α h).comm])
    (hα_τ := fun h q y ↦ by
      change (τ.f q ≫ (α h).f q) y = ((α h).f q ≫ τ.f q) y
      rw [hα_τ h q])
    (hπ_α := fun h q y ↦ by
      change ((α h).f q ≫ π.f q) y = (π.f q ≫ (α' h).f q) y
      rw [hπ_α h q])
    (hacyc := fun m hm y hy ↦ exact_d_of_isZero_homology K m (hvanish (m + 1) hm) y hy)
    (hz_not_bdry := hz_not_bdry)
    (hw := hw)
    (hα_z := hα_bdry)
  rcases hstep with ⟨hacyc', hw'_cyc, hw'_not_bdry, hα'_bdry⟩
  refine ⟨?_, ?_⟩
  · intro q hq
    cases q with
    | zero => omega
    | succ m => exact isZero_homology_of_exact_d K' m (hacyc' m hq)
  · obtain ⟨c', hic', hc'_ne⟩ := homology_class_of_cycle K' (π.f (r + 1) w) hw'_cyc hw'_not_bdry
    refine ⟨K'.homologyπ (r + 1) c', hc'_ne, fun h ↦ ?_⟩
    rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply,
      ← sub_eq_zero, ← map_sub]
    apply (homologyπ_eq_zero_iff_mem_range_d K' (r + 1) _).mpr
    obtain ⟨b', hb'⟩ := hα'_bdry h
    refine ⟨b', ?_⟩
    rw [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply,
      hic']
    exact hb'

end ModuleCatChainBridge

/-! ### Step 2: Free `ℤ[Fin k → ℤ]`-Grid Quotient Tower -/

section FreeGridTower

private abbrev FreeGrid (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R] : Type u :=
  (J × (Fin k → ℤ)) →₀ R

private def gridTranslateEquiv (J : Type u) (k : ℕ) (v : Fin k → ℤ) :
    (J × (Fin k → ℤ)) ≃ (J × (Fin k → ℤ)) where
  toFun p := (p.1, p.2 + v)
  invFun p := (p.1, p.2 - v)
  left_inv p := Prod.ext rfl (add_sub_cancel_right p.2 v)
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 v)

private def gridTranslate (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R] (v : Fin k → ℤ) :
    FreeGrid J k R →+ FreeGrid J k R :=
  Finsupp.mapDomain.addMonoidHom (gridTranslateEquiv J k v)

private lemma gridTranslate_single (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (v : Fin k → ℤ) (j : J) (u : Fin k → ℤ) (r : R) :
    gridTranslate J k R v (Finsupp.single (j, u) r) = Finsupp.single (j, u + v) r :=
  Finsupp.mapDomain_single

private lemma gridTranslate_apply_add (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (v : Fin k → ℤ) (f : FreeGrid J k R) (j : J) (u : Fin k → ℤ) :
    gridTranslate J k R v f (j, u + v) = f (j, u) := by
  change Finsupp.mapDomain (gridTranslateEquiv J k v) f (gridTranslateEquiv J k v (j, u)) =
    f (j, u)
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]

private lemma gridTranslate_comp (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (v₁ v₂ : Fin k → ℤ) (f : FreeGrid J k R) :
    gridTranslate J k R v₁ (gridTranslate J k R v₂ f) = gridTranslate J k R (v₂ + v₁) f := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ f) = Finsupp.mapDomain _ f
  rw [← Finsupp.mapDomain_comp]
  congr 1
  ext ⟨j, u⟩ <;> simp [gridTranslateEquiv, add_assoc]

private lemma gridTranslate_comm (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (v₁ v₂ : Fin k → ℤ) (f : FreeGrid J k R) :
    gridTranslate J k R v₁ (gridTranslate J k R v₂ f) =
      gridTranslate J k R v₂ (gridTranslate J k R v₁ f) := by
  rw [gridTranslate_comp, gridTranslate_comp, add_comm]

private def gridTau (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R] :
    FreeGrid J (k + 1) R →+ FreeGrid J (k + 1) R :=
  gridTranslate J (k + 1) R (Pi.single (Fin.last k) 1)

private def gridProj (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R] :
    FreeGrid J (k + 1) R →+ FreeGrid J k R :=
  Finsupp.mapDomain.addMonoidHom (fun p : J × (Fin (k + 1) → ℤ) ↦ (p.1, Fin.init p.2))

private def gridSection (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R] :
    FreeGrid J k R →+ FreeGrid J (k + 1) R :=
  Finsupp.mapDomain.addMonoidHom
    (fun p : J × (Fin k → ℤ) ↦ (p.1, @Fin.snoc k (fun _ ↦ ℤ) p.2 0))

private def gridTotalProj (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R] :
    FreeGrid J k R →+ (J →₀ R) :=
  Finsupp.mapDomain.addMonoidHom Prod.fst

private lemma snoc_add_single_last {k : ℕ} (u : Fin k → ℤ) (t : ℤ) :
    @Fin.snoc k (fun _ ↦ ℤ) u t + Pi.single (Fin.last k) (1 : ℤ) =
      @Fin.snoc k (fun _ ↦ ℤ) u (t + 1) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp [Fin.snoc_castSucc]

private lemma init_add_single_last {k : ℕ} (w : Fin (k + 1) → ℤ) :
    Fin.init (w + Pi.single (Fin.last k) (1 : ℤ)) = Fin.init w := by
  ext j
  simp [Fin.init]

private lemma init_add_snoc_zero {k : ℕ} (w : Fin (k + 1) → ℤ) (v : Fin k → ℤ) :
    Fin.init (w + @Fin.snoc k (fun _ ↦ ℤ) v 0) = Fin.init w + v := by
  ext j
  simp [Fin.init, Fin.snoc_castSucc]

private lemma gridProj_section (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (g : FreeGrid J k R) :
    gridProj J k R (gridSection J k R g) = g := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ g) = g
  rw [← Finsupp.mapDomain_comp]
  have hid : ((fun p : J × (Fin (k + 1) → ℤ) ↦ (p.1, Fin.init p.2)) ∘
      fun p : J × (Fin k → ℤ) ↦ (p.1, @Fin.snoc k (fun _ ↦ ℤ) p.2 0)) = id := by
    ext ⟨j, u⟩ <;> simp [Fin.init_snoc]
  rw [hid, Finsupp.mapDomain_id]

private lemma gridProj_surjective (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R] :
    Function.Surjective (gridProj J k R) :=
  fun g ↦ ⟨gridSection J k R g, gridProj_section J k R g⟩

private lemma gridProj_tau (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (f : FreeGrid J (k + 1) R) :
    gridProj J k R (gridTau J k R f) = gridProj J k R f := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ f) = Finsupp.mapDomain _ f
  rw [← Finsupp.mapDomain_comp]
  congr 1
  ext ⟨j, w⟩ <;> simp [gridTranslateEquiv, init_add_single_last]

private lemma gridProj_translate_snoc (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (v : Fin k → ℤ) (f : FreeGrid J (k + 1) R) :
    gridProj J k R (gridTranslate J (k + 1) R (@Fin.snoc k (fun _ ↦ ℤ) v 0) f) =
      gridTranslate J k R v (gridProj J k R f) := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ f) =
    Finsupp.mapDomain _ (Finsupp.mapDomain _ f)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  ext ⟨j, w⟩ <;> simp [gridTranslateEquiv, init_add_snoc_zero]

private lemma gridTotalProj_proj (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (f : FreeGrid J (k + 1) R) :
    gridTotalProj J k R (gridProj J k R f) = gridTotalProj J (k + 1) R f := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ f) = Finsupp.mapDomain _ f
  rw [← Finsupp.mapDomain_comp]
  rfl

private lemma gridTau_sub_injective (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (f : FreeGrid J (k + 1) R) (hf : gridTau J k R f - f = 0) : f = 0 := by
  have hfix : gridTau J k R f = f := sub_eq_zero.mp hf
  have hstep : ∀ (j : J) (u : Fin k → ℤ) (t : ℤ),
      f (j, @Fin.snoc k (fun _ ↦ ℤ) u (t + 1)) = f (j, @Fin.snoc k (fun _ ↦ ℤ) u t) := by
    intro j u t
    have h1 := gridTranslate_apply_add J (k + 1) R (Pi.single (Fin.last k) 1) f j
      (@Fin.snoc k (fun _ ↦ ℤ) u t)
    change gridTau J k R f (j, @Fin.snoc k (fun _ ↦ ℤ) u t + Pi.single (Fin.last k) 1) =
      f (j, @Fin.snoc k (fun _ ↦ ℤ) u t) at h1
    rw [snoc_add_single_last, hfix] at h1
    exact h1
  have hiter : ∀ (j : J) (u : Fin k → ℤ) (t : ℤ) (m : ℕ),
      f (j, @Fin.snoc k (fun _ ↦ ℤ) u (t + (m : ℤ))) = f (j, @Fin.snoc k (fun _ ↦ ℤ) u t) := by
    intro j u t m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      rw [← add_assoc, hstep, ih]
  by_contra hne
  obtain ⟨⟨j, w⟩, hmem⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hval : f (j, w) ≠ 0 := Finsupp.mem_support_iff.mp hmem
  let u := Fin.init w
  let t := w (Fin.last k)
  have hw : @Fin.snoc k (fun _ ↦ ℤ) u t = w := Fin.snoc_init_self w
  let ι : ℕ → f.support := fun m ↦
    ⟨(j, @Fin.snoc k (fun _ ↦ ℤ) u (t + (m : ℤ))),
      Finsupp.mem_support_iff.mpr (by rw [hiter, hw]; exact hval)⟩
  have hι_inj : Function.Injective ι := by
    intro m₁ m₂ hm
    have hlast := congrArg (fun x : f.support ↦ x.1.2 (Fin.last k)) hm
    simp only [ι, Fin.snoc_last] at hlast
    omega
  have : Infinite f.support := Infinite.of_injective ι hι_inj
  exact not_finite f.support

private lemma sub_section_proj_mem_range_tau_sub (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (f : FreeGrid J (k + 1) R) :
    ∃ y : FreeGrid J (k + 1) R,
      gridTau J k R y - y = f - gridSection J k R (gridProj J k R f) := by
  let snocZ := @Fin.snoc k (fun _ ↦ ℤ)
  let τmy : FreeGrid J (k + 1) R →+ FreeGrid J (k + 1) R :=
    gridTau J k R - AddMonoidHom.id _
  let δ : FreeGrid J (k + 1) R →+ FreeGrid J (k + 1) R :=
    AddMonoidHom.id _ - (gridSection J k R).comp (gridProj J k R)
  change δ f ∈ τmy.range
  have hsingle_int : ∀ (j : J) (u : Fin k → ℤ) (r : R) (t : ℤ),
      Finsupp.single (j, snocZ u t) r - Finsupp.single (j, snocZ u 0) r ∈ τmy.range := by
    intro j u r t
    induction t using Int.induction_on with
    | zero =>
      rw [sub_self]
      exact τmy.range.zero_mem
    | succ i ih =>
      have h1 : τmy (Finsupp.single (j, snocZ u (i : ℤ)) r) =
          Finsupp.single (j, snocZ u ((i : ℤ) + 1)) r -
            Finsupp.single (j, snocZ u (i : ℤ)) r := by
        simp only [τmy, snocZ, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, gridTau,
          gridTranslate_single, snoc_add_single_last]
      have heq : Finsupp.single (j, snocZ u ((i : ℤ) + 1)) r - Finsupp.single (j, snocZ u 0) r =
          τmy (Finsupp.single (j, snocZ u (i : ℤ)) r) +
            (Finsupp.single (j, snocZ u (i : ℤ)) r - Finsupp.single (j, snocZ u 0) r) := by
        rw [h1, sub_add_sub_cancel]
      rw [heq]
      exact τmy.range.add_mem ⟨Finsupp.single (j, snocZ u (i : ℤ)) r, rfl⟩ ih
    | pred i ih =>
      have h1 : τmy (Finsupp.single (j, snocZ u (-(i : ℤ) - 1)) r) =
          Finsupp.single (j, snocZ u (-(i : ℤ))) r -
            Finsupp.single (j, snocZ u (-(i : ℤ) - 1)) r := by
        simp only [τmy, snocZ, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, gridTau,
          gridTranslate_single, snoc_add_single_last]
        rw [sub_add_cancel]
      have heq :
          Finsupp.single (j, snocZ u (-(i : ℤ) - 1)) r - Finsupp.single (j, snocZ u 0) r =
          -τmy (Finsupp.single (j, snocZ u (-(i : ℤ) - 1)) r) +
            (Finsupp.single (j, snocZ u (-(i : ℤ))) r - Finsupp.single (j, snocZ u 0) r) := by
        rw [h1, neg_sub, sub_add_sub_cancel]
      rw [heq]
      exact τmy.range.add_mem (τmy.range.neg_mem ⟨_, rfl⟩) ih
  induction f using Finsupp.induction with
  | zero =>
    rw [map_zero]
    exact τmy.range.zero_mem
  | single_add p r g _ _ ih =>
    rw [map_add]
    refine τmy.range.add_mem ?_ ih
    rcases p with ⟨j, w⟩
    have hδ : δ (Finsupp.single (j, w) r) =
        Finsupp.single (j, snocZ (Fin.init w) (w (Fin.last k))) r -
          Finsupp.single (j, snocZ (Fin.init w) 0) r := by
      simp only [δ, snocZ, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
        gridProj, gridSection, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
        Fin.snoc_init_self]
    rw [hδ]
    exact hsingle_int j (Fin.init w) r (w (Fin.last k))

private lemma gridProj_eq_zero_iff (J : Type u) (k : ℕ) (R : Type u) [AddCommGroup R]
    (f : FreeGrid J (k + 1) R) :
    gridProj J k R f = 0 ↔ ∃ y : FreeGrid J (k + 1) R, gridTau J k R y - y = f := by
  constructor
  · intro hf
    obtain ⟨y, hy⟩ := sub_section_proj_mem_range_tau_sub J k R f
    rw [hf, map_zero, sub_zero] at hy
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    rw [map_sub, gridProj_tau, sub_self]

private def descendGridHom {J₁ J₂ : Type u} {k : ℕ} (R : Type u) [AddCommGroup R]
    (φ : FreeGrid J₁ (k + 1) R →+ FreeGrid J₂ (k + 1) R) :
    FreeGrid J₁ k R →+ FreeGrid J₂ k R :=
  (gridProj J₂ k R).comp (φ.comp (gridSection J₁ k R))

private lemma descendGridHom_proj {J₁ J₂ : Type u} {k : ℕ} (R : Type u) [AddCommGroup R]
    (φ : FreeGrid J₁ (k + 1) R →+ FreeGrid J₂ (k + 1) R)
    (hφ_tau : ∀ x, φ (gridTau J₁ k R x) = gridTau J₂ k R (φ x))
    (x : FreeGrid J₁ (k + 1) R) :
    descendGridHom R φ (gridProj J₁ k R x) = gridProj J₂ k R (φ x) := by
  obtain ⟨y, hy⟩ := sub_section_proj_mem_range_tau_sub J₁ k R x
  have hdiff : gridProj J₂ k R (φ x) - descendGridHom R φ (gridProj J₁ k R x) = 0 := by
    change gridProj J₂ k R (φ x) - gridProj J₂ k R (φ (gridSection J₁ k R (gridProj J₁ k R x))) = 0
    rw [← map_sub, ← map_sub, ← hy, map_sub, hφ_tau]
    exact (gridProj_eq_zero_iff J₂ k R _).mpr ⟨φ y, rfl⟩
  exact (sub_eq_zero.mp hdiff).symm

/-- `n`-step homological dimension shift from a `ℤ^n`-equivariant chain complex on
`FreeGrid (I q) n R` down to the base complex `(fun q ↦ I q →₀ R, d_base)`. -/
private theorem freeGridDescent {I : ℕ → Type u} {R : Type u} [AddCommGroup R]
    (d_base : ∀ q, (I (q + 1) →₀ R) →+ (I q →₀ R)) :
    ∀ (k : ℕ) {r : ℕ}
      (d : ∀ q, FreeGrid (I (q + 1)) k R →+ FreeGrid (I q) k R)
      (_hd : ∀ q (x : FreeGrid (I (q + 2)) k R), d q (d (q + 1) x) = 0)
      (_hd_tr : ∀ (v : Fin k → ℤ) q (x : FreeGrid (I (q + 1)) k R),
        d q (gridTranslate (I (q + 1)) k R v x) =
          gridTranslate (I q) k R v (d q x))
      (_hd_base : ∀ q (x : FreeGrid (I (q + 1)) k R),
        d_base q (gridTotalProj (I (q + 1)) k R x) =
          gridTotalProj (I q) k R (d q x))
      (_hacyc : ∀ m : ℕ, r < m + 1 → ∀ x : FreeGrid (I (m + 1)) k R,
        d m x = 0 → ∃ y : FreeGrid (I (m + 2)) k R, d (m + 1) y = x)
      {z : FreeGrid (I r) k R}
      (_hz_cyc : IsAddCycle (D := fun q ↦ FreeGrid (I q) k R) d r z)
      (_hz_not_bdry : ∀ b : FreeGrid (I (r + 1)) k R, d r b ≠ z)
      (_hz_inv : ∀ v : Fin k → ℤ, ∃ b : FreeGrid (I (r + 1)) k R,
        d r b = gridTranslate (I r) k R v z - z),
      ∃ z₀ : I (k + r) →₀ R,
        IsAddCycle (D := fun q ↦ I q →₀ R) d_base (k + r) z₀ ∧
          ∀ b₀ : I (k + r + 1) →₀ R, d_base (k + r) b₀ ≠ z₀ := by
  intro k
  have hcast : ∀ {k₁ k₂ : ℕ} (_h : k₁ = k₂) (z₀ : I k₁ →₀ R),
      IsAddCycle (D := fun q ↦ I q →₀ R) d_base k₁ z₀ →
      (∀ b₀ : I (k₁ + 1) →₀ R, d_base k₁ b₀ ≠ z₀) →
      ∃ z₁ : I k₂ →₀ R,
        IsAddCycle (D := fun q ↦ I q →₀ R) d_base k₂ z₁ ∧
          ∀ b₁ : I (k₂ + 1) →₀ R, d_base k₂ b₁ ≠ z₁ := by
    intro k₁ k₂ h z₀ hcyc hnb
    subst h
    exact ⟨z₀, hcyc, hnb⟩
  induction k with
  | zero =>
    intro r d _ _ hd_base _ z hz_cyc hz_not_bdry _
    have hbij : ∀ q, Function.Bijective (gridTotalProj (I q) 0 R) := by
      intro q
      refine Function.bijective_iff_has_inverse.mpr ⟨Finsupp.mapDomain (fun j ↦ (j, default)),
        fun x ↦ ?_, fun y ↦ ?_⟩
      · change Finsupp.mapDomain (fun j ↦ (j, default)) (Finsupp.mapDomain Prod.fst x) = x
        rw [← Finsupp.mapDomain_comp]
        have hid : ((fun j : I q ↦ (j, (default : Fin 0 → ℤ))) ∘ Prod.fst) = id :=
          funext fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)
        rw [hid, Finsupp.mapDomain_id]
      · change Finsupp.mapDomain Prod.fst (Finsupp.mapDomain (fun j ↦ (j, default)) y) = y
        rw [← Finsupp.mapDomain_comp]
        exact Finsupp.mapDomain_id
    refine hcast (Nat.zero_add r).symm (gridTotalProj (I r) 0 R z) ?_ ?_
    · cases r with
      | zero => trivial
      | succ m =>
        change d_base m (gridTotalProj (I (m + 1)) 0 R z) = 0
        rw [hd_base m z, hz_cyc, map_zero]
    · intro b₀ hb₀
      obtain ⟨b, rfl⟩ := (hbij (r + 1)).2 b₀
      rw [hd_base r b] at hb₀
      exact hz_not_bdry b ((hbij r).1 hb₀)
  | succ k ih =>
    intro r d hd hd_tr hd_base hacyc z _ hz_not_bdry hz_inv
    let d' : ∀ q, FreeGrid (I (q + 1)) k R →+ FreeGrid (I q) k R :=
      fun q ↦ descendGridHom R (d q)
    have hπ_d : ∀ q (x : FreeGrid (I (q + 1)) (k + 1) R),
        d' q (gridProj (I (q + 1)) k R x) = gridProj (I q) k R (d q x) :=
      fun q x ↦ descendGridHom_proj R (d q) (hd_tr (Pi.single (Fin.last k) 1) q) x
    have hd' : ∀ q (x' : FreeGrid (I (q + 2)) k R), d' q (d' (q + 1) x') = 0 := by
      intro q x'
      obtain ⟨x, rfl⟩ := gridProj_surjective (I (q + 2)) k R x'
      rw [hπ_d, hπ_d, hd, map_zero]
    have hd'_tr : ∀ (v : Fin k → ℤ) q (x' : FreeGrid (I (q + 1)) k R),
        d' q (gridTranslate (I (q + 1)) k R v x') =
          gridTranslate (I q) k R v (d' q x') := by
      intro v q x'
      obtain ⟨x, rfl⟩ := gridProj_surjective (I (q + 1)) k R x'
      rw [← gridProj_translate_snoc, hπ_d, hd_tr, gridProj_translate_snoc, hπ_d]
    have hd'_base : ∀ q (x' : FreeGrid (I (q + 1)) k R),
        d_base q (gridTotalProj (I (q + 1)) k R x') =
          gridTotalProj (I q) k R (d' q x') := by
      intro q x'
      obtain ⟨x, rfl⟩ := gridProj_surjective (I (q + 1)) k R x'
      rw [gridTotalProj_proj, hπ_d, gridTotalProj_proj, hd_base]
    obtain ⟨w, hw⟩ := hz_inv (Pi.single (Fin.last k) 1)
    have hstep := addChainShiftStep
      (d := d) (hd := hd) (d' := d')
      (τ := fun q ↦ gridTau (I q) k R)
      (hτ_d := fun q x ↦ hd_tr (Pi.single (Fin.last k) 1) q x)
      (π := fun q ↦ gridProj (I q) k R)
      (hπ_surj := fun q ↦ gridProj_surjective (I q) k R)
      (hπ_d := hπ_d)
      (hτ_inj := fun q x hx ↦ gridTau_sub_injective (I q) k R x hx)
      (hπ_ker := fun q x ↦ gridProj_eq_zero_iff (I q) k R x)
      (α := fun (v : Fin k → ℤ) q ↦
        gridTranslate (I q) (k + 1) R (@Fin.snoc k (fun _ ↦ ℤ) v 0))
      (α' := fun (v : Fin k → ℤ) q ↦ gridTranslate (I q) k R v)
      (hα_d := fun v q x ↦ hd_tr (@Fin.snoc k (fun _ ↦ ℤ) v 0) q x)
      (hα_τ := fun v q x ↦
        gridTranslate_comm (I q) (k + 1) R (@Fin.snoc k (fun _ ↦ ℤ) v 0) _ x)
      (hπ_α := fun v q x ↦ gridProj_translate_snoc (I q) k R v x)
      (hacyc := hacyc)
      (hz_not_bdry := hz_not_bdry)
      (hw := hw)
      (hα_z := fun v ↦ hz_inv (@Fin.snoc k (fun _ ↦ ℤ) v 0))
    rcases hstep with ⟨hacyc', hw'_cyc, hw'_not_bdry, hw'_inv⟩
    obtain ⟨z₀, hz₀_cyc, hz₀_not_bdry⟩ :=
      ih d' hd' hd'_tr hd'_base hacyc' hw'_cyc hw'_not_bdry hw'_inv
    exact hcast (by omega : k + (r + 1) = k + 1 + r) z₀ hz₀_cyc hz₀_not_bdry

end FreeGridTower

/-! ### Step 3: Bridge Between Singular Homology, Deck Action, and Cellular Chains -/

/-- Singular homology endomorphism of a space `E` in degree `q` with coefficients in `R` induced by
continuous left translation `y ↦ g • y` of a group `G` acting on `E`. -/
def coveringDeckHomologyMap {E : Type u} [TopologicalSpace E] {G : Type u} [Group G]
    [MulAction G E] [ContinuousConstSMul G E] {R : Type u} [CommRing R] (g : G) (q : ℕ) :
    ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of E) ⟶
    ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of E) :=
  ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
    (TopCat.ofHom ⟨fun y ↦ g • y, continuous_const_smul g⟩)

/-- Unapplied unfolding equation for `coveringDeckHomologyMap`. -/
theorem coveringDeckHomologyMap_def {E : Type u} [TopologicalSpace E] {G : Type u} [Group G]
    [MulAction G E] [ContinuousConstSMul G E] {R : Type u} [CommRing R] (g : G) (q : ℕ) :
    coveringDeckHomologyMap (E := E) (R := R) g q =
      ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map
        (TopCat.ofHom ⟨fun y ↦ g • y, continuous_const_smul g⟩) := by
  rfl

/-- The identity group element acts as the identity on singular homology. -/
@[simp]
theorem coveringDeckHomologyMap_one {E : Type u} [TopologicalSpace E] {G : Type u} [Group G]
    [MulAction G E] [ContinuousConstSMul G E] {R : Type u} [CommRing R] (q : ℕ) :
    coveringDeckHomologyMap (E := E) (R := R) (1 : G) q = 𝟙 _ := by
  rw [coveringDeckHomologyMap_def]
  have hid : (TopCat.ofHom ⟨fun y : E ↦ (1 : G) • y, continuous_const_smul (1 : G)⟩ :
      TopCat.of E ⟶ TopCat.of E) = 𝟙 (TopCat.of E) := by
    ext y
    exact one_smul G y
  rw [hid, CategoryTheory.Functor.map_id]

/-- Multiplicativity of the deck-transformation action on singular homology. -/
@[simp]
theorem coveringDeckHomologyMap_mul_apply {E : Type u} [TopologicalSpace E] {G : Type u} [Group G]
    [MulAction G E] [ContinuousConstSMul G E] {R : Type u} [CommRing R] (g h : G) (q : ℕ)
    (x : ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of E)) :
    coveringDeckHomologyMap g q (coveringDeckHomologyMap h q x) =
      coveringDeckHomologyMap (g * h) q x := by
  simp only [coveringDeckHomologyMap_def, ← ModuleCat.comp_apply, ← Functor.map_comp]
  have hcomp : (TopCat.ofHom ⟨fun y : E ↦ h • y, continuous_const_smul h⟩ ≫
      TopCat.ofHom ⟨fun y : E ↦ g • y, continuous_const_smul g⟩ :
        TopCat.of E ⟶ TopCat.of E) =
      TopCat.ofHom ⟨fun y : E ↦ (g * h) • y, continuous_const_smul (g * h)⟩ := by
    ext y
    exact (mul_smul g h y).symm
  rw [hcomp]

/-- Singular homology endomorphism of `TauCeti.UniversalCover x₀` in degree `q` with coefficients
in `R` induced by the deck transformation of `g : FundamentalGroup K x₀`. -/
def deckHomologyMap {K : Type u} [TopologicalSpace K] {x₀ : K} {R : Type u} [CommRing R]
    (g : FundamentalGroup K x₀) (q : ℕ) :
    ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of (TauCeti.UniversalCover x₀)) ⟶
    ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of (TauCeti.UniversalCover x₀)) :=
  coveringDeckHomologyMap g q

/-- Unapplied unfolding equation for `deckHomologyMap`. -/
theorem deckHomologyMap_def {K : Type u} [TopologicalSpace K] {x₀ : K} {R : Type u} [CommRing R]
    (g : FundamentalGroup K x₀) (q : ℕ) :
    deckHomologyMap (R := R) g q = coveringDeckHomologyMap g q := by
  rfl

/-- The trivial loop class acts as the identity on universal-cover singular homology. -/
@[simp]
theorem deckHomologyMap_one {K : Type u} [TopologicalSpace K] {x₀ : K} {R : Type u} [CommRing R]
    (q : ℕ) :
    deckHomologyMap (K := K) (x₀ := x₀) (R := R) 1 q = 𝟙 _ :=
  coveringDeckHomologyMap_one q

/-- Multiplicativity of the fundamental-group deck action on universal-cover singular homology. -/
@[simp]
theorem deckHomologyMap_mul_apply {K : Type u} [TopologicalSpace K] {x₀ : K}
    {R : Type u} [CommRing R] (g h : FundamentalGroup K x₀) (q : ℕ)
    (x : ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of (TauCeti.UniversalCover x₀))) :
    deckHomologyMap g q (deckHomologyMap h q x) = deckHomologyMap (g * h) q x :=
  coveringDeckHomologyMap_mul_apply g h q x

section CoveringBridge

open TauCeti

private lemma coverRestrict_cellularChainBasis {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (C : Set B) {G : Type u} [Group G] [MulAction G E]
    (hG : IsQuotientCoveringMap p G) [T2Space B] [CWComplex C] (R : Type u) [CommRing R]
    (q : ℕ) (c : let _ := cwComplexPreimage C hG.isCoveringMap; cell (p ⁻¹' C) q) :
    let _ := cwComplexPreimage C hG.isCoveringMap
    have _ := hG.isCoveringMap.t2Space
    (cellularChainGroupMap (p ⁻¹' C) C (isCellular_restrictPreimage C hG.isCoveringMap)
        (ModuleCat.of R R) q).hom (cellularChainBasis (p ⁻¹' C) R q c) =
      cellularChainBasis C R q (cellPreimageEquiv C hG.isCoveringMap q c).1 := by
  let _ := cwComplexPreimage C hG.isCoveringMap
  have _ := hG.isCoveringMap.t2Space
  refine cellularChainGroupMap_cellularChainBasis (p ⁻¹' C) C
    (isCellular_restrictPreimage C hG.isCoveringMap) R fun x hx _ ↦ ?_
  have h1 := apply_map_cellPreimageEquiv_symm C hG.isCoveringMap
    (cellPreimageEquiv C hG.isCoveringMap q c) hx
  rw [Equiv.symm_apply_apply] at h1
  exact h1

/-- **Quotient-covering homological dimension bound**: if `p : E → B` is a quotient covering map
with free abelian deck group `G ≃* Multiplicative (Fin n → ℤ)` over a Hausdorff CW complex `B`,
`H_q(E; R) = 0` for all `q > r`, and `G` fixes a nonzero homology class `x ≠ 0` in `H_r(E; R)`,
then `H_{n+r}(B; R)` is nontrivial and `((n + r : ℕ) : WithBot ℕ∞) ≤ RelCWComplex.cellDim (univ :
Set B)`. -/
theorem dimensionLemma_covering {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [T2Space B] [CWComplex (univ : Set B)] {p : E → B} {G : Type u} [Group G] [MulAction G E]
    [ContinuousConstSMul G E] (hG : IsQuotientCoveringMap p G) {R : Type u} [CommRing R]
    {n r : ℕ} (e : G ≃* Multiplicative (Fin n → ℤ))
    (hvanish : ∀ q > r,
      IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of E)))
    {x : ((singularHomologyFunctor.{u} (ModuleCat.{u} R) r).obj (ModuleCat.of R R)).obj
      (TopCat.of E)}
    (hx_ne : x ≠ 0)
    (hx_inv : ∀ g : G, coveringDeckHomologyMap g r x = x) :
    Nontrivial (((singularHomologyFunctor.{u} (ModuleCat.{u} R) (n + r)).obj
        (ModuleCat.of R R)).obj (TopCat.of B)) ∧
      (((n + r : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ RelCWComplex.cellDim (univ : Set B) := by
  let C : Set B := univ
  let _ := cwComplexPreimage C hG.isCoveringMap
  have _ := hG.isCoveringMap.t2Space
  let fUnivE : TopCat.of (p ⁻¹' C) ≅ TopCat.of E :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ E)
  let fUnivB : TopCat.of C ≅ TopCat.of B :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ B)
  let M : ModuleCat.{u} R := ModuleCat.of R R
  let L : ChainComplex (ModuleCat.{u} R) ℕ := cellularChainComplex (p ⁻¹' C) M
  let KB : ChainComplex (ModuleCat.{u} R) ℕ := cellularChainComplex C M
  let isoE (q : ℕ) : L.homology q ≅ ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj M).obj
      (TopCat.of E) :=
    cellularSingularHomologyIsoOfCWComplex (p ⁻¹' C) M q ≪≫
      ((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj M).mapIso fUnivE
  have hL_vanish : ∀ q > r, IsZero (L.homology q) :=
    fun q hq ↦ (hvanish q hq).of_iso (isoE q)
  let xL : L.homology r := (isoE r).inv x
  have hxL_ne : xL ≠ 0 := by
    intro h0
    apply hx_ne
    have h1 := congrArg (isoE r).hom h0
    simpa [xL] using h1
  have hxL_inv : ∀ g : G,
      HomologicalComplex.homologyMap
        (cellularChainComplexMap (p ⁻¹' C) (p ⁻¹' C) (isCellular_preimageSMul C hG g) M) r xL =
        xL := by
    intro g
    apply ((ModuleCat.mono_iff_injective (isoE r).hom).mp inferInstance)
    have hsmul_comm : preimageSMul C hG g ≫ fUnivE.hom =
        fUnivE.hom ≫ TopCat.ofHom ⟨fun y : E ↦ g • y, continuous_const_smul g⟩ := by
      ext y
      exact coe_preimageSMul_apply C hG g y
    have hnat : HomologicalComplex.homologyMap
          (cellularChainComplexMap (p ⁻¹' C) (p ⁻¹' C) (isCellular_preimageSMul C hG g) M) r ≫
          (isoE r).hom =
        (isoE r).hom ≫ coveringDeckHomologyMap g r := by
      simp only [isoE, Iso.trans_hom, Functor.mapIso_hom]
      rw [cellularSingularHomologyIsoOfCWComplex_hom_naturality_assoc, ← Functor.map_comp,
        hsmul_comm, Functor.map_comp, Category.assoc]
      rfl
    have happ := congrArg (fun φ ↦ φ xL) hnat
    simp only [ModuleCat.comp_apply, xL, Iso.inv_hom_id_apply] at happ
    exact happ.trans ((hx_inv g).trans ((isoE r).inv_hom_id_apply x).symm)
  obtain ⟨cL, hcL_eq, hzL_cyc, hzL_not_bdry⟩ := exists_cycle_of_homology_class L hxL_ne
  choose s hs using fun (q : ℕ) (i : cell C q) ↦
    exists_cellPreimageEquiv_fst_eq C hG.isCoveringMap hG.surjective (n := q) i
  let gridCellEquiv (q : ℕ) : (cell C q × (Fin n → ℤ)) ≃ cell (p ⁻¹' C) q :=
    let _ := cellPreimageMulAction C hG q
    (Equiv.prodCongr (Equiv.refl (cell C q))
      (Multiplicative.ofAdd.trans e.symm.toEquiv)).trans
      (Equiv.sigmaEquivProd (cell C q) G).symm |>.trans
      (sigmaSMulLiftEquiv C hG (s q) (hs q))
  let gridChainEquiv (q : ℕ) : FreeGrid (cell C q) n R ≃ₗ[R] (L.X q : ModuleCat.{u} R) :=
    (Finsupp.domLCongr (gridCellEquiv q)).trans
      ((cellularChainBasis (p ⁻¹' C) R q).repr.symm.trans
        (eqToIso (cellularChainComplex_X (p ⁻¹' C) M q).symm).toLinearEquiv)
  let baseChainEquiv (q : ℕ) : (cell C q →₀ R) ≃ₗ[R] (KB.X q : ModuleCat.{u} R) :=
    (cellularChainBasis C R q).repr.symm.trans
      (eqToIso (cellularChainComplex_X C M q).symm).toLinearEquiv
  let dGrid (q : ℕ) : FreeGrid (cell C (q + 1)) n R →+ FreeGrid (cell C q) n R :=
    ((gridChainEquiv q).symm.toLinearMap.comp
      ((L.d (q + 1) q).hom.comp (gridChainEquiv (q + 1)).toLinearMap)).toAddMonoidHom
  let dBase (q : ℕ) : (cell C (q + 1) →₀ R) →+ (cell C q →₀ R) :=
    ((baseChainEquiv q).symm.toLinearMap.comp
      ((KB.d (q + 1) q).hom.comp (baseChainEquiv (q + 1)).toLinearMap)).toAddMonoidHom
  have heqToHom : ∀ {A B : ModuleCat.{u} R} (h : A = B) (v : B),
      eqToHom h (eqToHom h.symm v) = v := by
    intro A B h v
    subst h
    rfl
  have hgrid_single : ∀ (q : ℕ) (i : cell C q) (v : Fin n → ℤ) (a : R),
      gridChainEquiv q (Finsupp.single (i, v) a) =
        let _ := cellPreimageMulAction C hG q
        eqToHom (cellularChainComplex_X (p ⁻¹' C) M q).symm
          (a • cellularChainBasis (p ⁻¹' C) R q (e.symm (Multiplicative.ofAdd v) • s q i)) := by
    intro q i v a
    let _ := cellPreimageMulAction C hG q
    simp [gridChainEquiv, gridCellEquiv, sigmaSMulLiftEquiv_apply]
  have hgrid_tr : ∀ (v : Fin n → ℤ) (q : ℕ) (f : FreeGrid (cell C q) n R),
      gridChainEquiv q (gridTranslate (cell C q) n R v f) =
        (cellularChainComplexMap (p ⁻¹' C) (p ⁻¹' C)
          (isCellular_preimageSMul C hG (e.symm (Multiplicative.ofAdd v))) M).f q
            (gridChainEquiv q f) := by
    intro v q f
    let _ := cellPreimageMulAction C hG q
    induction f using Finsupp.induction with
    | zero => simp
    | single_add p a g _ _ ih =>
      rw [map_add, map_add, map_add, map_add, ih]
      congr 1
      rcases p with ⟨i, u⟩
      rw [gridTranslate_single, hgrid_single, hgrid_single, cellularChainComplexMap_f]
      simp only [ModuleCat.comp_apply, map_smul, heqToHom]
      congr 2
      have hbasis := cellularChainRepresentation_cellularChainBasis C hG R
        (e.symm (Multiplicative.ofAdd v)) (e.symm (Multiplicative.ofAdd u) • s q i)
      rw [cellularChainRepresentation_apply] at hbasis
      have hmul : e.symm (Multiplicative.ofAdd (u + v)) =
          e.symm (Multiplicative.ofAdd v) * e.symm (Multiplicative.ofAdd u) := by
        rw [add_comm u v, ofAdd_add, map_mul]
      rw [hmul, mul_smul]
      exact hbasis.symm
  have hdGrid_sq : ∀ q (y : FreeGrid (cell C (q + 2)) n R), dGrid q (dGrid (q + 1) y) = 0 := by
    intro q y
    simp only [dGrid, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    have h0 : (L.d (q + 2) (q + 1) ≫ L.d (q + 1) q) (gridChainEquiv (q + 2) y) = 0 := by
      rw [L.d_comp_d]; rfl
    simp only [ModuleCat.comp_apply] at h0
    rw [h0, map_zero]
  have hdGrid_tr : ∀ (v : Fin n → ℤ) q (y : FreeGrid (cell C (q + 1)) n R),
      dGrid q (gridTranslate (cell C (q + 1)) n R v y) =
        gridTranslate (cell C q) n R v (dGrid q y) := by
    intro v q y
    apply (gridChainEquiv q).injective
    simp only [dGrid, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hgrid_tr]
    let φ := cellularChainComplexMap (p ⁻¹' C) (p ⁻¹' C)
      (isCellular_preimageSMul C hG (e.symm (Multiplicative.ofAdd v))) M
    change L.d (q + 1) q (φ.f (q + 1) (gridChainEquiv (q + 1) y)) =
      φ.f q (L.d (q + 1) q (gridChainEquiv (q + 1) y))
    simpa only [ModuleCat.comp_apply] using
      congrArg (fun ψ ↦ ψ (gridChainEquiv (q + 1) y)) (φ.comm (q + 1) q)
  have hcover_proj : ∀ (q : ℕ) (y : FreeGrid (cell C q) n R),
      baseChainEquiv q (gridTotalProj (cell C q) n R y) =
        (cellularChainComplexMap (p ⁻¹' C) C (isCellular_restrictPreimage C hG.isCoveringMap)
          M).f q (gridChainEquiv q y) := by
    intro q y
    let _ := cellPreimageMulAction C hG q
    induction y using Finsupp.induction with
    | zero => simp
    | single_add p a g _ _ ih =>
      rw [map_add, map_add, map_add, map_add, ih]
      congr 1
      rcases p with ⟨i, v⟩
      change baseChainEquiv q (Finsupp.mapDomain Prod.fst (Finsupp.single (i, v) a)) = _
      rw [Finsupp.mapDomain_single, hgrid_single, cellularChainComplexMap_f]
      simp only [baseChainEquiv, LinearEquiv.trans_apply, Module.Basis.repr_symm_single,
        Iso.toLinearEquiv_apply, eqToIso.hom, ModuleCat.comp_apply, map_smul, heqToHom]
      congr 2
      rw [coverRestrict_cellularChainBasis C hG R q, cellPreimageEquiv_smul_fst, hs q i]
  have hdGrid_base : ∀ q (y : FreeGrid (cell C (q + 1)) n R),
      dBase q (gridTotalProj (cell C (q + 1)) n R y) =
        gridTotalProj (cell C q) n R (dGrid q y) := by
    intro q y
    apply (baseChainEquiv q).injective
    simp only [dBase, dGrid, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hcover_proj]
    let πCov := cellularChainComplexMap (p ⁻¹' C) C
      (isCellular_restrictPreimage C hG.isCoveringMap) M
    change KB.d (q + 1) q (πCov.f (q + 1) (gridChainEquiv (q + 1) y)) =
      πCov.f q (L.d (q + 1) q (gridChainEquiv (q + 1) y))
    simpa only [ModuleCat.comp_apply] using
      congrArg (fun ψ ↦ ψ (gridChainEquiv (q + 1) y)) (πCov.comm (q + 1) q)
  have hdGrid_acyc : ∀ m : ℕ, r < m + 1 → ∀ y : FreeGrid (cell C (m + 1)) n R,
      dGrid m y = 0 → ∃ w : FreeGrid (cell C (m + 2)) n R, dGrid (m + 1) w = y := by
    intro m hm y hy
    have hdy : L.d (m + 1) m (gridChainEquiv (m + 1) y) = 0 := by
      have h1 := congrArg (gridChainEquiv m) hy
      simpa [dGrid] using h1
    obtain ⟨wL, hwL⟩ := exact_d_of_isZero_homology L m (hL_vanish (m + 1) hm) _ hdy
    refine ⟨(gridChainEquiv (m + 2)).symm wL, ?_⟩
    apply (gridChainEquiv (m + 1)).injective
    simpa [dGrid] using hwL
  let zGrid : FreeGrid (cell C r) n R := (gridChainEquiv r).symm (L.iCycles r cL)
  have hzGrid_cyc : IsAddCycle (D := fun q ↦ FreeGrid (cell C q) n R) dGrid r zGrid := by
    cases r with
    | zero => trivial
    | succ m =>
      have hzL_cyc' : L.d (m + 1) m (L.iCycles (m + 1) cL) = 0 := hzL_cyc
      change dGrid m zGrid = 0
      apply (gridChainEquiv m).injective
      simp [dGrid, zGrid]
  have hzGrid_not_bdry : ∀ b : FreeGrid (cell C (r + 1)) n R, dGrid r b ≠ zGrid := by
    intro b hb
    have h1 := congrArg (gridChainEquiv r) hb
    simp only [dGrid, zGrid, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h1
    exact hzL_not_bdry (gridChainEquiv (r + 1) b) h1
  have hzGrid_inv : ∀ v : Fin n → ℤ, ∃ b : FreeGrid (cell C (r + 1)) n R,
      dGrid r b = gridTranslate (cell C r) n R v zGrid - zGrid := by
    intro v
    let φ := cellularChainComplexMap (p ⁻¹' C) (p ⁻¹' C)
      (isCellular_preimageSMul C hG (e.symm (Multiplicative.ofAdd v))) M
    have h0 : L.homologyπ r (HomologicalComplex.cyclesMap φ r cL - cL) = 0 := by
      rw [map_sub, ← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality,
        ModuleCat.comp_apply, hcL_eq, hxL_inv _, sub_self]
    obtain ⟨bL, hbL⟩ := (homologyπ_eq_zero_iff_mem_range_d L r _).mp h0
    refine ⟨(gridChainEquiv (r + 1)).symm bL, ?_⟩
    apply (gridChainEquiv r).injective
    rw [map_sub, hgrid_tr]
    simp only [dGrid, zGrid, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    refine hbL.trans ?_
    rw [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  obtain ⟨z₀, hz₀_cyc, hz₀_not_bdry⟩ := freeGridDescent dBase n dGrid hdGrid_sq hdGrid_tr
    hdGrid_base hdGrid_acyc hzGrid_cyc hzGrid_not_bdry hzGrid_inv
  have hbase_cyc_map : ∀ (k : ℕ) (w₀ : cell C k →₀ R),
      IsAddCycle (D := fun q ↦ cell C q →₀ R) dBase k w₀ →
      IsAddCycle (D := fun q ↦ KB.X q) (fun q ↦ (KB.d (q + 1) q).hom.toAddMonoidHom) k
        (baseChainEquiv k w₀) := by
    intro k w₀ hw₀
    cases k with
    | zero => trivial
    | succ m =>
      have hw₀' : dBase m w₀ = 0 := hw₀
      change KB.d (m + 1) m (baseChainEquiv (m + 1) w₀) = 0
      have h1 := congrArg (baseChainEquiv m) hw₀'
      simpa [dBase] using h1
  let zB : KB.X (n + r) := baseChainEquiv (n + r) z₀
  have hzB_cyc : IsAddCycle (D := fun q ↦ KB.X q)
      (fun q ↦ (KB.d (q + 1) q).hom.toAddMonoidHom) (n + r) zB :=
    hbase_cyc_map (n + r) z₀ hz₀_cyc
  have hzB_not_bdry : ∀ bB : KB.X (n + r + 1), KB.d (n + r + 1) (n + r) bB ≠ zB := by
    intro bB hbB
    apply hz₀_not_bdry ((baseChainEquiv (n + r + 1)).symm bB)
    apply (baseChainEquiv (n + r)).injective
    simpa [dBase, zB] using hbB
  obtain ⟨cB, _, hcB_ne⟩ := homology_class_of_cycle KB zB hzB_cyc hzB_not_bdry
  let isoB : KB.homology (n + r) ≅
      ((singularHomologyFunctor.{u} (ModuleCat.{u} R) (n + r)).obj M).obj (TopCat.of B) :=
    cellularSingularHomologyIsoOfCWComplex C M (n + r) ≪≫
      ((singularHomologyFunctor.{u} (ModuleCat.{u} R) (n + r)).obj M).mapIso fUnivB
  have hntB : Nontrivial
      (((singularHomologyFunctor.{u} (ModuleCat.{u} R) (n + r)).obj M).obj (TopCat.of B)) := by
    refine ⟨⟨isoB.hom (KB.homologyπ (n + r) cB), 0, fun h0 ↦ hcB_ne ?_⟩⟩
    exact ((ModuleCat.mono_iff_injective isoB.hom).mp inferInstance) (by simpa using h0)
  have hcell_ne : Nonempty (cell C (n + r)) := by
    by_contra hempty
    have _ : IsEmpty (cell C (n + r)) := not_nonempty_iff.mp hempty
    exact hz₀_not_bdry 0 (Subsingleton.elim _ _)
  exact ⟨hntB, RelCWComplex.le_cellDim_of_nonempty_cell hcell_ne⟩

end CoveringBridge

/-! ### Step 4: Universal-Cover Dimension Bounds and Concrete `S¹` Witness -/

/-- **Homological dimension bound for free abelian fundamental groups (arbitrary `n : ℕ` and
coefficient ring `R`)**: for a path-connected Hausdorff CW complex `K` with
`π₁(K, x₀) ≃* Multiplicative (Fin n → ℤ)`, if `H_q(K̃; R) = 0` for all `q > r` and `π₁(K, x₀)`
fixes a nonzero element `x ≠ 0` of `H_r(K̃; R)`, then `H_{n+r}(K; R)` is nontrivial and
`((n + r : ℕ) : WithBot ℕ∞) ≤ RelCWComplex.cellDim (univ : Set K)`. -/
theorem dimensionLemma_nat {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] [PathConnectedSpace K] (x₀ : K) {R : Type u} [CommRing R]
    {n r : ℕ} (e : FundamentalGroup K x₀ ≃* Multiplicative (Fin n → ℤ))
    (hvanish : ∀ q > r,
      IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (TauCeti.UniversalCover x₀))))
    {x : ((singularHomologyFunctor.{u} (ModuleCat.{u} R) r).obj (ModuleCat.of R R)).obj
      (TopCat.of (TauCeti.UniversalCover x₀))}
    (hx_ne : x ≠ 0)
    (hx_inv : ∀ g : FundamentalGroup K x₀, deckHomologyMap g r x = x) :
    Nontrivial (((singularHomologyFunctor.{u} (ModuleCat.{u} R) (n + r)).obj
        (ModuleCat.of R R)).obj (TopCat.of K)) ∧
      (((n + r : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ RelCWComplex.cellDim (univ : Set K) :=
  dimensionLemma_covering TauCeti.UniversalCover.isQuotientCoveringMap e hvanish hx_ne hx_inv

/-- **Homological dimension bound for free abelian fundamental groups (universe-polymorphic
integral coefficients)**: let `K` be a path-connected Hausdorff CW complex with
`π₁(K, x₀) ≃* Multiplicative (Fin n → ℤ)` (`1 ≤ n`). If `H_q(K̃; ℤ) = 0` for all `q > r` and
`π₁(K, x₀)` acts trivially on a nonzero element `x ≠ 0` of `H_r(K̃; ℤ)` on the universal cover
`K̃ = TauCeti.UniversalCover x₀`, then `H_{n+r}(K; ℤ)` is nontrivial and
`((n + r : ℕ) : WithBot ℕ∞) ≤ RelCWComplex.cellDim (univ : Set K)`. -/
theorem dimensionLemma {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] [PathConnectedSpace K] (x₀ : K)
    {n r : ℕ} (hn : 1 ≤ n) (e : FundamentalGroup K x₀ ≃* Multiplicative (Fin n → ℤ))
    (hvanish : ∀ q > r,
      IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) q).obj
        (ModuleCat.of _ (ULift.{u} ℤ))).obj (TopCat.of (TauCeti.UniversalCover x₀))))
    {x : ((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) r).obj
      (ModuleCat.of _ (ULift.{u} ℤ))).obj (TopCat.of (TauCeti.UniversalCover x₀))}
    (hx_ne : x ≠ 0)
    (hx_inv : ∀ g : FundamentalGroup K x₀, deckHomologyMap g r x = x) :
    Nontrivial (((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) (n + r)).obj
        (ModuleCat.of _ (ULift.{u} ℤ))).obj (TopCat.of K)) ∧
      (((n + r : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ RelCWComplex.cellDim (univ : Set K) := by
  cases n with
  | zero => omega
  | succ k => exact dimensionLemma_nat x₀ e hvanish hx_ne hx_inv

/-- **`ConnectedSpace` formulation of `dimensionLemma`**: since every connected CW complex is
path-connected (`Topology.CWComplex.isConnected_iff_isPathConnected`), `dimensionLemma` holds
verbatim under `[ConnectedSpace K]`. -/
theorem dimensionLemma_connected {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] [ConnectedSpace K] (x₀ : K)
    {n r : ℕ} (hn : 1 ≤ n) (e : FundamentalGroup K x₀ ≃* Multiplicative (Fin n → ℤ))
    (hvanish : ∀ q > r,
      IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) q).obj
        (ModuleCat.of _ (ULift.{u} ℤ))).obj (TopCat.of (TauCeti.UniversalCover x₀))))
    {x : ((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) r).obj
      (ModuleCat.of _ (ULift.{u} ℤ))).obj (TopCat.of (TauCeti.UniversalCover x₀))}
    (hx_ne : x ≠ 0)
    (hx_inv : ∀ g : FundamentalGroup K x₀, deckHomologyMap g r x = x) :
    Nontrivial (((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) (n + r)).obj
        (ModuleCat.of _ (ULift.{u} ℤ))).obj (TopCat.of K)) ∧
      (((n + r : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ RelCWComplex.cellDim (univ : Set K) := by
  have : PathConnectedSpace K :=
    pathConnectedSpace_iff_univ.mpr
      (Topology.CWComplex.isConnected_iff_isPathConnected.mp isConnected_univ)
  exact dimensionLemma x₀ hn e hvanish hx_ne hx_inv

/-- **`Type 0` integral specialization of `dimensionLemma`** directly over `ModuleCat.{0} ℤ`. -/
theorem dimensionLemma_typeZero {K : Type} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] [PathConnectedSpace K] (x₀ : K)
    {n r : ℕ} (hn : 1 ≤ n) (e : FundamentalGroup K x₀ ≃* Multiplicative (Fin n → ℤ))
    (hvanish : ∀ q > r,
      IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.UniversalCover x₀))))
    {x : ((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) r).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.UniversalCover x₀))}
    (hx_ne : x ≠ 0)
    (hx_inv : ∀ g : FundamentalGroup K x₀, deckHomologyMap g r x = x) :
    Nontrivial (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) (n + r)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of K)) ∧
      (((n + r : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ RelCWComplex.cellDim (univ : Set K) := by
  cases n with
  | zero => omega
  | succ k => exact dimensionLemma_nat x₀ e hvanish hx_ne hx_inv

section CircleWitness

open TauCeti

/-- **Concrete `S¹` non-vacuity witness (`n = 1`, `r = 0`)**: on `Sphere1` equipped with its
`1`-dimensional CW structure, `π₁(S¹, east) ≃* Multiplicative (Fin 1 → ℤ)`, the universal cover
is contractible so `H_q(S̃¹; ℤ) = 0` for all `q > 0` and `π₁(S¹)` acts trivially on a nonzero
generator `x ≠ 0` of `H_0(S̃¹; ℤ)`, and `dimensionLemma_typeZero` yields both
`Nontrivial H_1(S¹; ℤ)` and `((1 + 0 : ℕ) : WithBot ℕ∞) ≤ cellDim (univ : Set Sphere1)`. -/
theorem dimensionLemma_circle_witness :
    let _ := sphereCWComplex (Fintype.card_fin 2)
    let _ := AlgebraicTopology.cwComplexUniv (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    PathConnectedSpace Sphere1 ∧
      Nonempty (FundamentalGroup Sphere1 Sphere1.east ≃* Multiplicative (Fin 1 → ℤ)) ∧
      (∀ q > 0, IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (UniversalCover Sphere1.east)))) ∧
      (∃ x : ((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of (UniversalCover Sphere1.east)),
        x ≠ 0 ∧ ∀ g : FundamentalGroup Sphere1 Sphere1.east, deckHomologyMap g 0 x = x) ∧
      Nontrivial (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) (1 + 0)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of Sphere1)) ∧
      (((1 + 0 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
        RelCWComplex.cellDim (univ : Set Sphere1) := by
  let _ := sphereCWComplex (Fintype.card_fin 2)
  let _ := AlgebraicTopology.cwComplexUniv (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have he : Sphere1 ≃ₜ AddCircle (1 : ℝ) :=
    EuclideanSpace.sphereHomeomorphCircle.trans
      (AddCircle.homeomorphCircle one_ne_zero).symm
  have hK : IsEilenbergMacLaneSpaceOne (Multiplicative ℤ) Sphere1 Sphere1.east :=
    (AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero 0).of_homotopyEquiv
      he.symm.toHomotopyEquiv Sphere1.east
  have hconn : PathConnectedSpace Sphere1 := hK.isAspherical.pathConnectedSpace
  obtain ⟨e₁⟩ := hK.nonempty_fundamentalGroupMulEquiv
  let eFin : Multiplicative ℤ ≃* Multiplicative (Fin 1 → ℤ) :=
    { toFun x := Multiplicative.ofAdd fun _ ↦ Multiplicative.toAdd x
      invFun y := Multiplicative.ofAdd (Multiplicative.toAdd y 0)
      left_inv _ := rfl
      right_inv y := by
        apply Multiplicative.toAdd.injective
        ext i
        rw [Subsingleton.elim i 0]
        rfl
      map_mul' _ _ := rfl }
  let e : FundamentalGroup Sphere1 Sphere1.east ≃* Multiplicative (Fin 1 → ℤ) :=
    e₁.trans eFin
  have hG : IsQuotientCoveringMap
      (UniversalCover.proj : UniversalCover Sphere1.east → Sphere1)
      (FundamentalGroup Sphere1 Sphere1.east) :=
    UniversalCover.isQuotientCoveringMap
  have _ : ContractibleSpace (univ : Set (UniversalCover Sphere1.east)) :=
    hG.isCoveringMap.contractibleSpace_preimage_univ_of_isAspherical
      (UniversalCover.proj_basepointLift Sphere1.east) hK.isAspherical
  have hcontr : ContractibleSpace (UniversalCover Sphere1.east) :=
    (Homeomorph.Set.univ (UniversalCover Sphere1.east)).toHomotopyEquiv.symm.contractibleSpace
  have hvanish : ∀ q > 0, IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) q).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (UniversalCover Sphere1.east))) := by
    intro q hq
    cases q with
    | zero => omega
    | succ m => exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  have hrank : Module.finrank ℤ (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (UniversalCover Sphere1.east))) = 1 := by
    simp [ModuleCat.finrank_singularHomology_of_contractibleSpace]
  have _ : Nontrivial (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (UniversalCover Sphere1.east))) := by
    by_contra hsub
    have _ : Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (UniversalCover Sphere1.east))) :=
      not_nontrivial_iff_subsingleton.mp hsub
    rw [Module.finrank_zero_of_subsingleton] at hrank
    exact zero_ne_one hrank
  obtain ⟨x, hx_ne⟩ := exists_ne (0 : (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (UniversalCover Sphere1.east))))
  have hx_inv : ∀ g : FundamentalGroup Sphere1 Sphere1.east,
      deckHomologyMap g 0 x = x := by
    intro g
    obtain ⟨⟨heUnit⟩⟩ := id hcontr
    let eH := heUnit.singularHomologyIso (ModuleCat.of ℤ ℤ) 0
    apply ((ModuleCat.mono_iff_injective eH.hom).mp inferInstance)
    have hconst : (TopCat.ofHom ⟨fun y ↦ g • y, continuous_const_smul g⟩ ≫
        TopCat.ofHom heUnit.toFun :
          TopCat.of (UniversalCover Sphere1.east) ⟶ TopCat.of PUnit) =
        TopCat.ofHom heUnit.toFun := by
      ext y
    have hcomp : deckHomologyMap (R := ℤ) g 0 ≫ eH.hom = eH.hom := by
      rw [deckHomologyMap_def, coveringDeckHomologyMap_def,
        ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, ← Functor.map_comp, hconst]
    exact congrArg (fun φ ↦ φ x) hcomp
  obtain ⟨hnt1, hdim1⟩ := dimensionLemma_typeZero Sphere1.east (le_refl 1) e
    hvanish hx_ne hx_inv
  exact ⟨hconn, ⟨e⟩, hvanish, ⟨x, hx_ne, hx_inv⟩, hnt1, hdim1⟩

end CircleWitness

end Papers.arxiv_2408_02785
