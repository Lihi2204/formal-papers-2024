module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, "Zeta functions of certain
   quadratic orders", arXiv:2402.08007, https://arxiv.org/abs/2402.08007, DOI:
   https://doi.org/10.1016/j.jnt.2023.06.002. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2402_08007.PrincipalTypes

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# High/Low Structure, Type Fibers, and Orbit-Space Bijections

This module formalizes the middle part of Section 4 (*Study of the Principal Part*) of Malors
Espinosa, *Zeta Functions of Certain Quadratic Orders* (`arXiv:2402.08007v1`):

1. **High absorption and low-ideal linear structure**: high-threshold membership in $\mathcal{O}_n$
   (`nonsplit_mem_mainOrder_of_threshold_le`, `split_mem_mainOrder_of_threshold_le`), invariance of
   the first-coordinate valuation $\eta_p(I) < n$ for low ideals (`nonsplitLowEtaP`,
   `splitLowEtaP`), and the linear structure of low types ($d e$ and $(d, d)$ for $d < n$).
2. **Type fibers $X_\omega$ and $\mathcal{O}_n^{[\omega]}$**: ideal fibers `nonsplitIdealsOfType`
   and `splitIdealsOfType`, generator sets `nonsplitRepsOfType` and `splitRepsOfType`,
   $\mathcal{O}_n^\times$-action carriers `NonsplitRepOfType` and `SplitRepOfType`, high-type
   ambient characterizations, empty non-linear low fibers, and orbit quotient bijections
   $\mathcal{O}_n^{[\omega]} / \mathcal{O}_n^\times \simeq X_\omega$.
3. **Uniformizer factorization and equivariant orbit-index lemmas**: discrete valuation unit-power
   factorization `dvr_addVal_eq_coe_iff_exists_unit_mul_pow` and subgroup orbit-index identities for
   equivariant bijections onto unit groups.

## Main declarations

- `Papers.«arxiv-2402.08007».nonsplit_mem_mainOrder_of_threshold_le`,
  `Papers.«arxiv-2402.08007».split_mem_mainOrder_of_threshold_le`,
  `Papers.«arxiv-2402.08007».nonsplitLowEtaP`, `Papers.«arxiv-2402.08007».splitLowEtaP`,
  `Papers.«arxiv-2402.08007».nonsplitIdealType_eq_of_isLowIdeal`,
  `Papers.«arxiv-2402.08007».splitIdealType_eq_of_isLowIdeal`.
- `Papers.«arxiv-2402.08007».nonsplitIdealsOfType`, `Papers.«arxiv-2402.08007».splitIdealsOfType`,
  `Papers.«arxiv-2402.08007».nonsplitRepsOfType`, `Papers.«arxiv-2402.08007».splitRepsOfType`,
  `Papers.«arxiv-2402.08007».NonsplitRepOfType`, `Papers.«arxiv-2402.08007».SplitRepOfType`,
  `Papers.«arxiv-2402.08007».nonsplitOrbitEquivIdealsOfType`,
  `Papers.«arxiv-2402.08007».splitOrbitEquivIdealsOfType`.

## Source correspondence

- Section 4 (`highabsorption`, type fibers $X_\omega$ and $\mathcal{O}_n^{[\omega]}$, and low-ideal
  propositions, `main.tex:737-777, 796-848`): `nonsplit_mem_mainOrder_of_threshold_le`,
  `split_mem_mainOrder_of_threshold_le`, `nonsplitIdealsOfType`, `splitIdealsOfType`,
  `nonsplitRepsOfType`, `splitRepsOfType`, `nonsplitOrbitEquivIdealsOfType`,
  `splitOrbitEquivIdealsOfType`, `nonsplitLowEtaP`, `splitLowEtaP`,
  `nonsplitIdealType_eq_of_isLowIdeal`, `splitIdealType_eq_of_isLowIdeal`.
-/

public section

open ValuativeRel IsLocalRing

namespace Papers.arxiv_2402_08007

/-! ### Part 1: High absorption and low-ideal linear structure -/

section HighAbsorptionAndLowStructure

private lemma addVal_add_of_lt {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a b : R}
    (h : IsDiscreteValuationRing.addVal R a < IsDiscreteValuationRing.addVal R b) :
    IsDiscreteValuationRing.addVal R (a + b) = IsDiscreteValuationRing.addVal R a := by
  have hneg1 : IsDiscreteValuationRing.addVal R (-b) = IsDiscreteValuationRing.addVal R b :=
    (IsDiscreteValuationRing.addVal R).map_neg b
  have hle : IsDiscreteValuationRing.addVal R a ≤ IsDiscreteValuationRing.addVal R (a + b) :=
    (min_eq_left h.le).symm.trans_le IsDiscreteValuationRing.addVal_add
  refine le_antisymm ?_ hle
  by_contra hnot
  have hmin : IsDiscreteValuationRing.addVal R a <
      min (IsDiscreteValuationRing.addVal R (a + b)) (IsDiscreteValuationRing.addVal R (-b)) :=
    lt_min (not_le.mp hnot) (hneg1.symm ▸ h)
  have htri : min (IsDiscreteValuationRing.addVal R (a + b))
      (IsDiscreteValuationRing.addVal R (-b)) ≤ IsDiscreteValuationRing.addVal R a := by
    simpa only [add_neg_cancel_right] using
      (IsDiscreteValuationRing.addVal_add (a := a + b) (b := -b))
  exact lt_irrefl _ (hmin.trans_le htri)

/-- High absorption in the nonsplit case: every $x \in \mathcal{O}_L$ with $\eta(x) \ge t_n = n e$
belongs to $\mathcal{O}_n$. -/
theorem nonsplit_mem_mainOrder_of_threshold_le {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] {n : ℕ} {x : 𝒪[L]}
    (hx : (nonsplitThreshold K L n : ℕ∞) ≤ nonsplitEta x) :
    x ∈ mainOrder K 𝒪[L] n := by
  rw [nonsplitEta_def, nonsplitElemType_def] at hx
  have hx_mem : x ∈ 𝓂[L] ^ (nonsplitThreshold K L n) :=
    TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mpr hx
  have hmap : (𝓂[K] ^ n).map (algebraMap 𝒪[K] 𝒪[L]) = 𝓂[L] ^ (nonsplitThreshold K L n) := by
    rw [Ideal.map_pow, TauCeti.map_maximalIdeal_eq_maximalIdeal_pow K L, nonsplitThreshold_def,
      mul_comm, pow_mul]
  rw [mem_mainOrder_iff]
  exact ⟨0, x, hmap ▸ hx_mem, by simp⟩

/-- High absorption in the split case: every $x \in \mathcal{O}_K \times \mathcal{O}_K$ with
$\eta(x) \ge t_n = n$ belongs to $\mathcal{O}_n$. -/
theorem split_mem_mainOrder_of_threshold_le {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {x : 𝒪[K] × 𝒪[K]}
    (hx : (splitThreshold n : ℕ∞) ≤ splitEta x) :
    x ∈ mainOrder K (𝒪[K] × 𝒪[K]) n := by
  rw [splitThreshold_def, splitEta_def, le_min_iff] at hx
  have hx₁ : x.1 ∈ 𝓂[K] ^ n :=
    TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mpr hx.1
  have hx₂ : x.2 ∈ 𝓂[K] ^ n :=
    TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mpr hx.2
  let M : Ideal (𝒪[K] × 𝒪[K]) := (𝓂[K] ^ n).map (algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]))
  have hdecomp : x = algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) x.1 * (1, 0) +
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) x.2 * (0, 1) := by ext <;> simp
  rw [mem_mainOrder_iff]
  exact ⟨0, x, hdecomp ▸ M.add_mem (M.mul_mem_right _ (Ideal.mem_map_of_mem _ hx₁))
    (M.mul_mem_right _ (Ideal.mem_map_of_mem _ hx₂)), by simp⟩

section NonsplitLow

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- For a low ideal $I \in \mathfrak{P}_n$ in the nonsplit case and any generator
$\alpha = a + b p^n \Delta \in R(I)$, we have $v_K(a) < n$ and $e(L/K) \cdot v_K(a) =
\varepsilon(I)$, so $v_K(a)$ is independent of the generator $\alpha \in R(I)$ chosen. -/
theorem nonsplit_lowIdeal_fst_addVal (pb : PowerBasis 𝒪[K] 𝒪[L]) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} {I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)}
    (hlow : IsNonsplitLowIdeal I) {α : mainOrder K 𝒪[L] n} (hα : α ∈ principalGenerators I.1)
    {a b : 𝒪[K]}
    (hdecomp : (α : 𝒪[L]) = algebraMap 𝒪[K] 𝒪[L] a + algebraMap 𝒪[K] 𝒪[L] (b * p ^ n) * pb.gen) :
    IsDiscreteValuationRing.addVal 𝒪[K] a < (n : ℕ∞) ∧
      TauCeti.ramificationIndex K L • IsDiscreteValuationRing.addVal 𝒪[K] a =
        (nonsplitIdealType I : ℕ∞) := by
  have hα_type := (coe_nonsplitIdealType_eq_of_mem_principalGenerators I hα).symm
  have hlt_nat : nonsplitIdealType I < n * TauCeti.ramificationIndex K L := by
    rwa [isNonsplitLowIdeal_iff, nonsplitIdealEta_def, nonsplitThreshold_def] at hlow
  have hlt_ne : (nonsplitIdealType I : ℕ∞) < ((n * TauCeti.ramificationIndex K L : ℕ) : ℕ∞) :=
    Nat.cast_lt.mpr hlt_nat
  have htail : ((n * TauCeti.ramificationIndex K L : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] (b * p ^ n) * pb.gen) := by
    rw [IsDiscreteValuationRing.addVal_mul, map_mul, IsDiscreteValuationRing.addVal_mul,
      TauCeti.addVal_algebraMap, TauCeti.addVal_algebraMap, hp.addVal_pow, nsmul_eq_mul, mul_comm]
    exact le_add_self.trans (le_self_add.trans_eq (by push_cast; rfl))
  have ha_lt : IsDiscreteValuationRing.addVal 𝒪[K] a < (n : ℕ∞) := by
    by_contra hge
    have haL : ((n * TauCeti.ramificationIndex K L : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] a) := by
      rw [TauCeti.addVal_algebraMap, nsmul_eq_mul, Nat.cast_mul, mul_comm]
      exact mul_le_mul_right (not_lt.mp hge) _
    have hmin : ((n * TauCeti.ramificationIndex K L : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal 𝒪[L] (α : 𝒪[L]) := by
      rw [hdecomp]
      exact (le_min haL htail).trans IsDiscreteValuationRing.addVal_add
    rw [← nonsplitElemType_def, hα_type] at hmin
    exact lt_irrefl _ (hlt_ne.trans_le hmin)
  let t : ℕ := (IsDiscreteValuationRing.addVal 𝒪[K] a).toNat
  have ht_coe : (t : ℕ∞) = IsDiscreteValuationRing.addVal 𝒪[K] a :=
    ENat.natCast_toNat (ne_top_of_lt ha_lt)
  have haL_lt_tail :
      IsDiscreteValuationRing.addVal 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] a) <
        IsDiscreteValuationRing.addVal 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] (b * p ^ n) * pb.gen) := by
    calc
      IsDiscreteValuationRing.addVal 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] a)
          = ((TauCeti.ramificationIndex K L * t : ℕ) : ℕ∞) := by
            rw [TauCeti.addVal_algebraMap, ← ht_coe, nsmul_eq_mul, Nat.cast_mul]
      _ < ((n * TauCeti.ramificationIndex K L : ℕ) : ℕ∞) := by
            rw [mul_comm]
            exact Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_right
              (Nat.cast_lt.mp (ht_coe.trans_lt ha_lt)) TauCeti.ramificationIndex_pos)
      _ ≤ _ := htail
  refine ⟨ha_lt, ?_⟩
  rw [← hα_type, nonsplitElemType_def, hdecomp, addVal_add_of_lt haL_lt_tail,
    TauCeti.addVal_algebraMap]

private lemma exists_nonsplitLow_fst (hdeg : Module.finrank K L = 2) {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)} (hlow : IsNonsplitLowIdeal I) :
    ∃ a : 𝒪[K], IsDiscreteValuationRing.addVal 𝒪[K] a < (n : ℕ∞) ∧
      TauCeti.ramificationIndex K L • IsDiscreteValuationRing.addVal 𝒪[K] a =
        (nonsplitIdealType I : ℕ∞) := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let α := (principalGenerators_nonempty I).some
  obtain ⟨⟨a, b⟩, hdecomp, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n α.1).mp α.2
  exact ⟨a, nonsplit_lowIdeal_fst_addVal pb hp hlow (principalGenerators_nonempty I).some_mem
    hdecomp⟩

/-- The common valuation $\eta_p(I) = v_K(a) \in \mathbb{N}$ of the first coordinate of all
generators $a + b p^n \Delta \in R(I)$ of a low ideal $I \in \mathfrak{P}_n$ in the nonsplit case.
-/
noncomputable def nonsplitLowEtaP (hdeg : Module.finrank K L = 2) {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)} (hlow : IsNonsplitLowIdeal I) : ℕ :=
  (IsDiscreteValuationRing.addVal 𝒪[K] (exists_nonsplitLow_fst hdeg hlow).choose).toNat

/-- For any power basis `pb`, uniformizer `p`, and generator `α = a + b p^n Δ ∈ R(I)` of a
low ideal `I`, `(nonsplitLowEtaP hdeg hlow : ℕ∞) = addVal 𝒪[K] a`. -/
theorem coe_nonsplitLowEtaP_eq_addVal (hdeg : Module.finrank K L = 2)
    (pb : PowerBasis 𝒪[K] 𝒪[L]) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)} (hlow : IsNonsplitLowIdeal I)
    {α : mainOrder K 𝒪[L] n} (hα : α ∈ principalGenerators I.1) {a b : 𝒪[K]}
    (hdecomp : (α : 𝒪[L]) = algebraMap 𝒪[K] 𝒪[L] a + algebraMap 𝒪[K] 𝒪[L] (b * p ^ n) * pb.gen) :
    (nonsplitLowEtaP hdeg hlow : ℕ∞) = IsDiscreteValuationRing.addVal 𝒪[K] a := by
  obtain ⟨hlt₀, heq₀⟩ := (exists_nonsplitLow_fst hdeg hlow).choose_spec
  obtain ⟨hlt, heq⟩ := nonsplit_lowIdeal_fst_addVal pb hp hlow hα hdecomp
  have hcoe₀ : (nonsplitLowEtaP hdeg hlow : ℕ∞) =
      IsDiscreteValuationRing.addVal 𝒪[K] (exists_nonsplitLow_fst hdeg hlow).choose :=
    ENat.natCast_toNat (ne_top_of_lt hlt₀)
  let t : ℕ := (IsDiscreteValuationRing.addVal 𝒪[K] a).toNat
  have ht : (t : ℕ∞) = IsDiscreteValuationRing.addVal 𝒪[K] a :=
    ENat.natCast_toNat (ne_top_of_lt hlt)
  have hmul : TauCeti.ramificationIndex K L * nonsplitLowEtaP hdeg hlow =
      TauCeti.ramificationIndex K L * t := Nat.cast_injective (R := ℕ∞) <| by
    rw [Nat.cast_mul, Nat.cast_mul, hcoe₀, ht, ← nsmul_eq_mul, ← nsmul_eq_mul, heq₀, heq]
  rw [Nat.eq_of_mul_eq_mul_left TauCeti.ramificationIndex_pos hmul, ht]

/-- For every low ideal $I \in \mathfrak{P}_n$ in the nonsplit case, $\eta_p(I) < n$. -/
theorem nonsplitLowEtaP_lt (hdeg : Module.finrank K L = 2) {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)} (hlow : IsNonsplitLowIdeal I) :
    nonsplitLowEtaP hdeg hlow < n := by
  obtain ⟨hlt₀, _⟩ := (exists_nonsplitLow_fst hdeg hlow).choose_spec
  exact Nat.cast_lt.mp ((ENat.natCast_toNat (ne_top_of_lt hlt₀)).trans_lt hlt₀)

/-- Linear low-type identity in the nonsplit case: $\eta(I) = e(L/K) \cdot \eta_p(I)$. -/
theorem nonsplitIdealEta_eq_mul_lowEtaP (hdeg : Module.finrank K L = 2) {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)} (hlow : IsNonsplitLowIdeal I) :
    nonsplitIdealEta I = TauCeti.ramificationIndex K L * nonsplitLowEtaP hdeg hlow := by
  obtain ⟨hlt₀, heq₀⟩ := (exists_nonsplitLow_fst hdeg hlow).choose_spec
  apply Nat.cast_injective (R := ℕ∞)
  rw [nonsplitIdealEta_def, Nat.cast_mul, nonsplitLowEtaP, ENat.natCast_toNat (ne_top_of_lt hlt₀),
    ← nsmul_eq_mul, heq₀]

/-- Every low ideal $I \in \mathfrak{P}_n$ in the nonsplit case has valuation type of the form
$d \cdot e(L/K)$ for some $d < n$. -/
theorem nonsplitIdealType_eq_of_isLowIdeal (hdeg : Module.finrank K L = 2) {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)} (hlow : IsNonsplitLowIdeal I) :
    ∃ d < n, nonsplitIdealType I = d * TauCeti.ramificationIndex K L :=
  ⟨nonsplitLowEtaP hdeg hlow, nonsplitLowEtaP_lt hdeg hlow, by
    rw [← nonsplitIdealEta_def, nonsplitIdealEta_eq_mul_lowEtaP hdeg hlow, mul_comm]⟩

end NonsplitLow

section SplitLow

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- For a low ideal $I \in \mathfrak{P}_n$ in the split case and any generator
$\alpha = a + b p^n \Delta \in R(I)$, we have $v_K(a) < n$ and both coordinates of $\varepsilon(I)$
equal $v_K(a)$, independent of the generator $\alpha \in R(I)$ chosen. -/
theorem split_lowIdeal_fst_addVal (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hlow : IsSplitLowIdeal I) {α : mainOrder K (𝒪[K] × 𝒪[K]) n}
    (hα : α ∈ principalGenerators I.1) {a b : 𝒪[K]}
    (hdecomp : (α : 𝒪[K] × 𝒪[K]) =
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) a +
        algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (b * p ^ n) * pb.gen) :
    IsDiscreteValuationRing.addVal 𝒪[K] a < (n : ℕ∞) ∧
      IsDiscreteValuationRing.addVal 𝒪[K] a = ((splitIdealType I).1 : ℕ∞) ∧
      IsDiscreteValuationRing.addVal 𝒪[K] a = ((splitIdealType I).2 : ℕ∞) := by
  have hα_type := coe_splitIdealType_eq_of_mem_principalGenerators I hα
  have h1_eq : ((splitIdealType I).1 : ℕ∞) =
      IsDiscreteValuationRing.addVal 𝒪[K] (α : 𝒪[K] × 𝒪[K]).1 := congrArg Prod.fst hα_type
  have h2_eq : ((splitIdealType I).2 : ℕ∞) =
      IsDiscreteValuationRing.addVal 𝒪[K] (α : 𝒪[K] × 𝒪[K]).2 := congrArg Prod.snd hα_type
  have hcoord1 : (α : 𝒪[K] × 𝒪[K]).1 = a + (b * p ^ n) * pb.gen.1 := congrArg Prod.fst hdecomp
  have hcoord2 : (α : 𝒪[K] × 𝒪[K]).2 = a + (b * p ^ n) * pb.gen.2 := congrArg Prod.snd hdecomp
  have htail : ∀ g : 𝒪[K], (n : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[K] ((b * p ^ n) * g) :=
    fun g ↦ by
      rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul, hp.addVal_pow]
      exact le_add_self.trans le_self_add
  have ha_lt : IsDiscreteValuationRing.addVal 𝒪[K] a < (n : ℕ∞) := by
    by_contra hge
    have hge' : (n : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[K] a := not_lt.mp hge
    have hge1 : n ≤ (splitIdealType I).1 := Nat.cast_le (α := ℕ∞).mp <| by
      rw [h1_eq, hcoord1]
      exact (le_min hge' (htail pb.gen.1)).trans IsDiscreteValuationRing.addVal_add
    have hge2 : n ≤ (splitIdealType I).2 := Nat.cast_le (α := ℕ∞).mp <| by
      rw [h2_eq, hcoord2]
      exact (le_min hge' (htail pb.gen.2)).trans IsDiscreteValuationRing.addVal_add
    have hlow' := (isSplitLowType_iff n (splitIdealType I)).mp ((isSplitLowIdeal_iff I).mp hlow)
    rcases hlow' with hlt1 | hlt2 <;> omega
  exact ⟨ha_lt,
    by rw [h1_eq, hcoord1, addVal_add_of_lt (ha_lt.trans_le (htail pb.gen.1))],
    by rw [h2_eq, hcoord2, addVal_add_of_lt (ha_lt.trans_le (htail pb.gen.2))]⟩

private lemma exists_splitLow_fst {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hlow : IsSplitLowIdeal I) :
    ∃ a : 𝒪[K], IsDiscreteValuationRing.addVal 𝒪[K] a < (n : ℕ∞) ∧
      IsDiscreteValuationRing.addVal 𝒪[K] a = ((splitIdealType I).1 : ℕ∞) ∧
      IsDiscreteValuationRing.addVal 𝒪[K] a = ((splitIdealType I).2 : ℕ∞) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let α := (principalGenerators_nonempty I).some
  obtain ⟨⟨a, b⟩, hdecomp, _⟩ :=
    (mem_mainOrder_iff_exists_unique (splitPowerBasis K) (splitPowerBasis_dim K) hp n α.1).mp α.2
  exact ⟨a, split_lowIdeal_fst_addVal (splitPowerBasis K) hp hlow
    (principalGenerators_nonempty I).some_mem hdecomp⟩

/-- The common valuation $\eta_p(I) = v_K(a) \in \mathbb{N}$ of the first coordinate of all
generators $a + b p^n \Delta \in R(I)$ of a low ideal $I \in \mathfrak{P}_n$ in the split case. -/
noncomputable def splitLowEtaP {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hlow : IsSplitLowIdeal I) : ℕ :=
  (IsDiscreteValuationRing.addVal 𝒪[K] (exists_splitLow_fst hlow).choose).toNat

/-- For any power basis `pb`, uniformizer `p`, and generator `α = a + b p^n Δ ∈ R(I)` of a
low ideal `I` in the split case, `(splitLowEtaP hlow : ℕ∞) = addVal 𝒪[K] a`. -/
theorem coe_splitLowEtaP_eq_addVal (pb : PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K])) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hlow : IsSplitLowIdeal I) {α : mainOrder K (𝒪[K] × 𝒪[K]) n}
    (hα : α ∈ principalGenerators I.1) {a b : 𝒪[K]}
    (hdecomp : (α : 𝒪[K] × 𝒪[K]) =
      algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) a +
        algebraMap 𝒪[K] (𝒪[K] × 𝒪[K]) (b * p ^ n) * pb.gen) :
    (splitLowEtaP hlow : ℕ∞) = IsDiscreteValuationRing.addVal 𝒪[K] a := by
  obtain ⟨hlt₀, h1₀, _⟩ := (exists_splitLow_fst hlow).choose_spec
  obtain ⟨_, h1, _⟩ := split_lowIdeal_fst_addVal pb hp hlow hα hdecomp
  rw [splitLowEtaP, ENat.natCast_toNat (ne_top_of_lt hlt₀), h1₀, ← h1]

/-- For every low ideal $I \in \mathfrak{P}_n$ in the split case, $\eta_p(I) < n$. -/
theorem splitLowEtaP_lt {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hlow : IsSplitLowIdeal I) : splitLowEtaP hlow < n := by
  obtain ⟨hlt₀, _, _⟩ := (exists_splitLow_fst hlow).choose_spec
  exact Nat.cast_lt.mp ((ENat.natCast_toNat (ne_top_of_lt hlt₀)).trans_lt hlt₀)

/-- Linear low-type identity in the split case: $\varepsilon(I) = (\eta_p(I), \eta_p(I))$. -/
theorem splitIdealType_eq_lowEtaP {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hlow : IsSplitLowIdeal I) :
    splitIdealType I = (splitLowEtaP hlow, splitLowEtaP hlow) := by
  obtain ⟨hlt₀, h1₀, h2₀⟩ := (exists_splitLow_fst hlow).choose_spec
  have hcoe : (splitLowEtaP hlow : ℕ∞) =
      IsDiscreteValuationRing.addVal 𝒪[K] (exists_splitLow_fst hlow).choose :=
    ENat.natCast_toNat (ne_top_of_lt hlt₀)
  exact Prod.ext
    (Nat.cast_injective (h1₀.symm.trans hcoe.symm))
    (Nat.cast_injective (h2₀.symm.trans hcoe.symm))

/-- Every low ideal $I \in \mathfrak{P}_n$ in the split case has diagonal valuation type $(d, d)$
for some $d < n$. -/
theorem splitIdealType_eq_of_isLowIdeal {n : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hlow : IsSplitLowIdeal I) :
    ∃ d < n, splitIdealType I = (d, d) :=
  ⟨splitLowEtaP hlow, splitLowEtaP_lt hlow, splitIdealType_eq_lowEtaP hlow⟩

end SplitLow

end HighAbsorptionAndLowStructure

/-! ### Part 2: Type fibers $X_\omega$, $\mathcal{O}_n^{[\omega]}$, and orbit bijections -/

section NonsplitFibers

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- The fiber $X_\omega = \{I \in \mathfrak{P}_n \mid \varepsilon(I) = \omega\}$ of finite-index
principal ideals of type $\omega$ in the nonsplit case. -/
def nonsplitIdealsOfType (n ω : ℕ) : Set (finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) :=
  {I | nonsplitIdealType I = ω}

lemma nonsplitIdealsOfType_def (n ω : ℕ) :
    nonsplitIdealsOfType K L n ω = {I | nonsplitIdealType I = ω} := by rfl

@[simp, grind =]
lemma mem_nonsplitIdealsOfType_iff {K' L' : Type*} [Field K'] [ValuativeRel K']
    [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [Field L'] [ValuativeRel L']
    [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [Algebra K' L']
    [ValuativeExtension K' L'] {n ω : ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K' 𝒪[L'] n)} :
    I ∈ nonsplitIdealsOfType K' L' n ω ↔ nonsplitIdealType I = ω := by rfl

/-- The subset $\mathcal{O}_n^{[\omega]} = \bigsqcup_{\varepsilon(I) = \omega} R(I) \subseteq
\mathcal{O}_n$ of principal generators of type $\omega$ in the nonsplit case. -/
def nonsplitRepsOfType (n ω : ℕ) : Set (mainOrder K 𝒪[L] n) :=
  {α | ∃ I ∈ nonsplitIdealsOfType K L n ω, α ∈ principalGenerators I.1}

lemma nonsplitRepsOfType_def (n ω : ℕ) :
    nonsplitRepsOfType K L n ω =
      {α | ∃ I ∈ nonsplitIdealsOfType K L n ω, α ∈ principalGenerators I.1} := by rfl

@[simp, grind =]
lemma mem_nonsplitRepsOfType_iff {K' L' : Type*} [Field K'] [ValuativeRel K']
    [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [Field L'] [ValuativeRel L']
    [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [Algebra K' L']
    [ValuativeExtension K' L'] {n ω : ℕ} {α : mainOrder K' 𝒪[L'] n} :
    α ∈ nonsplitRepsOfType K' L' n ω ↔
      ∃ I ∈ nonsplitIdealsOfType K' L' n ω, α ∈ principalGenerators I.1 := by rfl

/-- Carrier type for the left-multiplication $\mathcal{O}_n^\times$-action on
$\mathcal{O}_n^{[\omega]}$ in the nonsplit case. -/
@[ext]
structure NonsplitRepOfType (n ω : ℕ) where
  /-- The underlying element of $\mathcal{O}_n$. -/
  val : mainOrder K 𝒪[L] n
  /-- Proof that `val` belongs to $\mathcal{O}_n^{[\omega]}$. -/
  property : val ∈ nonsplitRepsOfType K L n ω

/-- Left-multiplication action of $\mathcal{O}_n^\times$ on $\mathcal{O}_n^{[\omega]}$ in the
nonsplit case. -/
noncomputable instance instMulActionNonsplitRepOfType (n ω : ℕ) :
    MulAction (mainOrder K 𝒪[L] n)ˣ (NonsplitRepOfType K L n ω) where
  smul u x := ⟨(u : mainOrder K 𝒪[L] n) * x.val, by
    rcases mem_nonsplitRepsOfType_iff.mp x.property with ⟨I, hI, hα⟩
    exact mem_nonsplitRepsOfType_iff.mpr
      ⟨I, hI, (unit_mul_mem_principalGenerators_iff u x.val).mpr hα⟩⟩
  one_smul x := NonsplitRepOfType.ext (one_mul x.val)
  mul_smul u v x := NonsplitRepOfType.ext (mul_assoc _ _ x.val)

@[simp]
lemma nonsplitRepOfType_smul_val {K' L' : Type*} [Field K'] [ValuativeRel K']
    [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [Field L'] [ValuativeRel L']
    [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [Algebra K' L']
    [ValuativeExtension K' L'] {n ω : ℕ} (u : (mainOrder K' 𝒪[L'] n)ˣ)
    (x : NonsplitRepOfType K' L' n ω) :
    (u • x).val = (u : mainOrder K' 𝒪[L'] n) * x.val := by rfl

variable {K L}

/-- Characterization of $\mathcal{O}_n^{[\omega]}$ inside $\mathcal{O}_n$ via element type:
$\alpha \in \mathcal{O}_n^{[\omega]}$ iff $\varepsilon(\alpha) = \omega$. -/
theorem mem_nonsplitRepsOfType_iff_elemType_eq (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    {α : mainOrder K 𝒪[L] n} :
    α ∈ nonsplitRepsOfType K L n ω ↔ nonsplitElemType (α : 𝒪[L]) = (ω : ℕ∞) := by
  rw [mem_nonsplitRepsOfType_iff]
  constructor
  · rintro ⟨I, hI, hα⟩
    rw [← coe_nonsplitIdealType_eq_of_mem_principalGenerators I hα,
      mem_nonsplitIdealsOfType_iff.mp hI]
  · intro htype
    have hne : (α : 𝒪[L]) ≠ 0 :=
      nonsplitElemType_ne_top_iff.mp (htype ▸ ENat.natCast_ne_top ω)
    let I : finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n) :=
      ⟨Ideal.span {α}, nonsplit_span_mem_finiteIndexPrincipalIdeals hdeg hne⟩
    have hα : α ∈ principalGenerators I.1 := mem_principalGenerators_iff.mpr rfl
    have hI : nonsplitIdealType I = ω := Nat.cast_injective <|
      (coe_nonsplitIdealType_eq_of_mem_principalGenerators I hα).trans htype
    exact ⟨I, mem_nonsplitIdealsOfType_iff.mpr hI, hα⟩

/-- For any high type $\omega \ge n e$, the ambient image of $\mathcal{O}_n^{[\omega]}$ inside
$\mathcal{O}_L$ is $\{x \in \mathcal{O}_L \mid \varepsilon(x) = \omega\}$. -/
theorem nonsplit_image_repsOfType_eq_of_isHighType (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    (hω : IsNonsplitHighType K L n ω) :
    Subtype.val '' nonsplitRepsOfType K L n ω =
      {x : 𝒪[L] | nonsplitElemType x = (ω : ℕ∞)} := by
  ext x
  simp only [Set.mem_image, mem_nonsplitRepsOfType_iff_elemType_eq hdeg, Set.mem_ofPred_eq]
  refine ⟨fun ⟨α, hα, hx⟩ ↦ hx ▸ hα, fun hx ↦ ?_⟩
  have hmem : x ∈ mainOrder K 𝒪[L] n := nonsplit_mem_mainOrder_of_threshold_le <| by
    rw [nonsplitEta_def, hx]
    exact Nat.cast_le.mpr ((isNonsplitHighType_iff K L n ω).mp hω)
  exact ⟨⟨x, hmem⟩, hx, rfl⟩

/-- Any nonsplit low type $\omega < n e$ not divisible by $e(L/K)$ has empty ideal fiber $X_\omega$.
-/
theorem nonsplitIdealsOfType_eq_empty_of_not_dvd (hdeg : Module.finrank K L = 2) {n ω : ℕ}
    (hlow : IsNonsplitLowType K L n ω) (hndvd : ¬ TauCeti.ramificationIndex K L ∣ ω) :
    nonsplitIdealsOfType K L n ω = ∅ := by
  ext I
  simp only [mem_nonsplitIdealsOfType_iff, Set.mem_empty_iff_false, iff_false]
  intro hI
  have hlowI : IsNonsplitLowIdeal I := by
    rw [isNonsplitLowIdeal_iff, nonsplitIdealEta_def, hI]
    exact (isNonsplitLowType_iff K L n ω).mp hlow
  obtain ⟨d, _, hd_eq⟩ := nonsplitIdealType_eq_of_isLowIdeal hdeg hlowI
  exact hndvd ⟨d, by rw [← hI, hd_eq, mul_comm]⟩

variable (K L) in
/-- Orbit-space bijection $\mathcal{O}_n^{[\omega]} / \mathcal{O}_n^\times \simeq X_\omega$ in the
nonsplit case, sending the $\mathcal{O}_n^\times$-orbit of $\alpha$ to $\alpha \mathcal{O}_n$. -/
noncomputable def nonsplitOrbitEquivIdealsOfType (n ω : ℕ) :
    MulAction.orbitRel.Quotient (mainOrder K 𝒪[L] n)ˣ (NonsplitRepOfType K L n ω) ≃
      nonsplitIdealsOfType K L n ω := by
  let toIdeal : NonsplitRepOfType K L n ω → nonsplitIdealsOfType K L n ω := fun α ↦
    let hfin : Ideal.span {α.val} ∈ finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n) := by
      obtain ⟨I, _, hα⟩ := mem_nonsplitRepsOfType_iff.mp α.property
      exact (mem_principalGenerators_iff.mp hα).symm ▸ I.2
    ⟨⟨Ideal.span {α.val}, hfin⟩, by
      obtain ⟨I, hI, hα⟩ := mem_nonsplitRepsOfType_iff.mp α.property
      have hJI : (⟨Ideal.span {α.val}, hfin⟩ :
          finiteIndexPrincipalIdeals (mainOrder K 𝒪[L] n)) = I :=
        Subtype.ext (mem_principalGenerators_iff.mp hα)
      exact hJI.symm ▸ hI⟩
  let qMap : MulAction.orbitRel.Quotient (mainOrder K 𝒪[L] n)ˣ (NonsplitRepOfType K L n ω) →
      nonsplitIdealsOfType K L n ω :=
    Quotient.lift toIdeal fun α β hrel ↦ by
      rcases MulAction.orbitRel_apply.mp hrel with ⟨u, hu⟩
      apply Subtype.ext; apply Subtype.ext
      change Ideal.span {α.val} = Ideal.span {β.val}
      have hαβ : α.val = (u : mainOrder K 𝒪[L] n) * β.val := congrArg NonsplitRepOfType.val hu.symm
      rw [← mem_principalGenerators_iff, hαβ, unit_mul_mem_principalGenerators_iff,
        mem_principalGenerators_iff]
  refine Equiv.ofBijective qMap ⟨?_, ?_⟩
  · intro q₁ q₂ hEq
    induction q₁ using Quotient.inductionOn' with | h α =>
    induction q₂ using Quotient.inductionOn' with | h β =>
    have hspan : (toIdeal α).1 = (toIdeal β).1 := congrArg Subtype.val hEq
    have hα : α.val ∈ principalGenerators (toIdeal α).1.1 := mem_principalGenerators_iff.mpr rfl
    have hβ : β.val ∈ principalGenerators (toIdeal α).1.1 :=
      mem_principalGenerators_iff.mpr (congrArg Subtype.val hspan).symm
    obtain ⟨u, hu, _⟩ :=
      nonsplit_existsUnique_unit_mul_eq_of_mem_principalGenerators (toIdeal α).1 hβ hα
    exact Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨u, NonsplitRepOfType.ext hu⟩)
  · rintro ⟨I, hI⟩
    let α₀ := (principalGenerators_nonempty I).some
    have hα₀ : α₀ ∈ principalGenerators I.1 := (principalGenerators_nonempty I).some_mem
    refine ⟨Quotient.mk'' ⟨α₀, mem_nonsplitRepsOfType_iff.mpr ⟨I, hI, hα₀⟩⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (mem_principalGenerators_iff.mp hα₀))

end NonsplitFibers

section SplitFibers

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The fiber $X_\omega = \{I \in \mathfrak{P}_n \mid \varepsilon(I) = \omega\}$ of finite-index
principal ideals of type $\omega$ in the split case. -/
def splitIdealsOfType (n : ℕ) (ω : ℕ × ℕ) :
    Set (finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :=
  {I | splitIdealType I = ω}

lemma splitIdealsOfType_def (n : ℕ) (ω : ℕ × ℕ) :
    splitIdealsOfType K n ω = {I | splitIdealType I = ω} := by rfl

@[simp, grind =]
lemma mem_splitIdealsOfType_iff {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] {n : ℕ} {ω : ℕ × ℕ}
    {I : finiteIndexPrincipalIdeals (mainOrder K' (𝒪[K'] × 𝒪[K']) n)} :
    I ∈ splitIdealsOfType K' n ω ↔ splitIdealType I = ω := by rfl

/-- The subset $\mathcal{O}_n^{[\omega]} = \bigsqcup_{\varepsilon(I) = \omega} R(I) \subseteq
\mathcal{O}_n$ of principal generators of type $\omega$ in the split case. -/
def splitRepsOfType (n : ℕ) (ω : ℕ × ℕ) : Set (mainOrder K (𝒪[K] × 𝒪[K]) n) :=
  {α | ∃ I ∈ splitIdealsOfType K n ω, α ∈ principalGenerators I.1}

lemma splitRepsOfType_def (n : ℕ) (ω : ℕ × ℕ) :
    splitRepsOfType K n ω =
      {α | ∃ I ∈ splitIdealsOfType K n ω, α ∈ principalGenerators I.1} := by rfl

@[simp, grind =]
lemma mem_splitRepsOfType_iff {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] {n : ℕ} {ω : ℕ × ℕ}
    {α : mainOrder K' (𝒪[K'] × 𝒪[K']) n} :
    α ∈ splitRepsOfType K' n ω ↔
      ∃ I ∈ splitIdealsOfType K' n ω, α ∈ principalGenerators I.1 := by rfl

/-- Carrier type for the left-multiplication $\mathcal{O}_n^\times$-action on
$\mathcal{O}_n^{[\omega]}$ in the split case. -/
@[ext]
structure SplitRepOfType (n : ℕ) (ω : ℕ × ℕ) where
  /-- The underlying element of $\mathcal{O}_n$. -/
  val : mainOrder K (𝒪[K] × 𝒪[K]) n
  /-- Proof that `val` belongs to $\mathcal{O}_n^{[\omega]}$. -/
  property : val ∈ splitRepsOfType K n ω

/-- Left-multiplication action of $\mathcal{O}_n^\times$ on $\mathcal{O}_n^{[\omega]}$ in the
split case. -/
noncomputable instance instMulActionSplitRepOfType (n : ℕ) (ω : ℕ × ℕ) :
    MulAction (mainOrder K (𝒪[K] × 𝒪[K]) n)ˣ (SplitRepOfType K n ω) where
  smul u x := ⟨(u : mainOrder K (𝒪[K] × 𝒪[K]) n) * x.val, by
    rcases mem_splitRepsOfType_iff.mp x.property with ⟨I, hI, hα⟩
    exact mem_splitRepsOfType_iff.mpr
      ⟨I, hI, (unit_mul_mem_principalGenerators_iff u x.val).mpr hα⟩⟩
  one_smul x := SplitRepOfType.ext (one_mul x.val)
  mul_smul u v x := SplitRepOfType.ext (mul_assoc _ _ x.val)

@[simp]
lemma splitRepOfType_smul_val {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K'] {n : ℕ} {ω : ℕ × ℕ}
    (u : (mainOrder K' (𝒪[K'] × 𝒪[K']) n)ˣ) (x : SplitRepOfType K' n ω) :
    (u • x).val = (u : mainOrder K' (𝒪[K'] × 𝒪[K']) n) * x.val := by rfl

variable {K}

/-- Characterization of $\mathcal{O}_n^{[\omega]}$ inside $\mathcal{O}_n$ in the split case:
$\alpha \in \mathcal{O}_n^{[\omega]}$ iff $\varepsilon(\alpha) = (\omega_1, \omega_2)$. -/
theorem mem_splitRepsOfType_iff_elemType_eq {n : ℕ} {ω : ℕ × ℕ}
    {α : mainOrder K (𝒪[K] × 𝒪[K]) n} :
    α ∈ splitRepsOfType K n ω ↔
      splitElemType (α : 𝒪[K] × 𝒪[K]) = ((ω.1 : ℕ∞), (ω.2 : ℕ∞)) := by
  rw [mem_splitRepsOfType_iff]
  constructor
  · rintro ⟨I, hI, hα⟩
    rw [← coe_splitIdealType_eq_of_mem_principalGenerators I hα, mem_splitIdealsOfType_iff.mp hI]
  · intro htype
    have h₁_val : IsDiscreteValuationRing.addVal 𝒪[K] (α : 𝒪[K] × 𝒪[K]).1 = (ω.1 : ℕ∞) := by
      rw [← splitElemType_fst]; exact congrArg Prod.fst htype
    have h₂_val : IsDiscreteValuationRing.addVal 𝒪[K] (α : 𝒪[K] × 𝒪[K]).2 = (ω.2 : ℕ∞) := by
      rw [← splitElemType_snd]; exact congrArg Prod.snd htype
    have h₁ : (α : 𝒪[K] × 𝒪[K]).1 ≠ 0 :=
      IsDiscreteValuationRing.addVal_eq_top_iff.not.mp (h₁_val ▸ ENat.natCast_ne_top ω.1)
    have h₂ : (α : 𝒪[K] × 𝒪[K]).2 ≠ 0 :=
      IsDiscreteValuationRing.addVal_eq_top_iff.not.mp (h₂_val ▸ ENat.natCast_ne_top ω.2)
    let I : finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n) :=
      ⟨Ideal.span {α}, split_span_mem_finiteIndexPrincipalIdeals h₁ h₂⟩
    have hα : α ∈ principalGenerators I.1 := mem_principalGenerators_iff.mpr rfl
    have hc := (coe_splitIdealType_eq_of_mem_principalGenerators I hα).trans htype
    have hI : splitIdealType I = ω := Prod.ext
      (Nat.cast_injective (congrArg Prod.fst hc)) (Nat.cast_injective (congrArg Prod.snd hc))
    exact ⟨I, mem_splitIdealsOfType_iff.mpr hI, hα⟩

/-- For any split high type $\omega$ ($n \le \omega_1, \omega_2$), the ambient image of
$\mathcal{O}_n^{[\omega]}$ inside $\mathcal{O}_K \times \mathcal{O}_K$ is
$\{x \in \mathcal{O}_K \times \mathcal{O}_K \mid \varepsilon(x) = \omega\}$. -/
theorem split_image_repsOfType_eq_of_isHighType {n : ℕ} {ω : ℕ × ℕ} (hω : IsSplitHighType n ω) :
    Subtype.val '' splitRepsOfType K n ω =
      {x : 𝒪[K] × 𝒪[K] | splitElemType x = ((ω.1 : ℕ∞), (ω.2 : ℕ∞))} := by
  obtain ⟨hω₁, hω₂⟩ := (isSplitHighType_iff n ω).mp hω
  ext x
  simp only [Set.mem_image, mem_splitRepsOfType_iff_elemType_eq, Set.mem_ofPred_eq]
  refine ⟨fun ⟨α, hα, hx⟩ ↦ hx ▸ hα, fun hx ↦ ?_⟩
  have hmem : x ∈ mainOrder K (𝒪[K] × 𝒪[K]) n := split_mem_mainOrder_of_threshold_le <| by
    rw [splitThreshold_def, splitEta_def, hx, le_min_iff]
    exact ⟨Nat.cast_le.mpr hω₁, Nat.cast_le.mpr hω₂⟩
  exact ⟨⟨x, hmem⟩, hx, rfl⟩

/-- Any off-diagonal split low type ($\omega_1 \ne \omega_2$) has empty ideal fiber $X_\omega$. -/
theorem splitIdealsOfType_eq_empty_of_ne {n : ℕ} {ω : ℕ × ℕ}
    (hlow : IsSplitLowType n ω) (hne : ω.1 ≠ ω.2) :
    splitIdealsOfType K n ω = ∅ := by
  ext I
  simp only [mem_splitIdealsOfType_iff, Set.mem_empty_iff_false, iff_false]
  intro hI
  have hlowI : IsSplitLowIdeal I := by rw [isSplitLowIdeal_iff, hI]; exact hlow
  obtain ⟨d, _, hd_eq⟩ := splitIdealType_eq_of_isLowIdeal hlowI
  exact hne (by rw [← hI, hd_eq])

variable (K) in
/-- Orbit-space bijection $\mathcal{O}_n^{[\omega]} / \mathcal{O}_n^\times \simeq X_\omega$ in the
split case. -/
noncomputable def splitOrbitEquivIdealsOfType (n : ℕ) (ω : ℕ × ℕ) :
    MulAction.orbitRel.Quotient (mainOrder K (𝒪[K] × 𝒪[K]) n)ˣ (SplitRepOfType K n ω) ≃
      splitIdealsOfType K n ω := by
  let toIdeal : SplitRepOfType K n ω → splitIdealsOfType K n ω := fun α ↦
    let hfin : Ideal.span {α.val} ∈ finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n) := by
      obtain ⟨I, _, hα⟩ := mem_splitRepsOfType_iff.mp α.property
      exact (mem_principalGenerators_iff.mp hα).symm ▸ I.2
    ⟨⟨Ideal.span {α.val}, hfin⟩, by
      obtain ⟨I, hI, hα⟩ := mem_splitRepsOfType_iff.mp α.property
      have hJI : (⟨Ideal.span {α.val}, hfin⟩ :
          finiteIndexPrincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) = I :=
        Subtype.ext (mem_principalGenerators_iff.mp hα)
      exact hJI.symm ▸ hI⟩
  let qMap : MulAction.orbitRel.Quotient (mainOrder K (𝒪[K] × 𝒪[K]) n)ˣ (SplitRepOfType K n ω) →
      splitIdealsOfType K n ω :=
    Quotient.lift toIdeal fun α β hrel ↦ by
      rcases MulAction.orbitRel_apply.mp hrel with ⟨u, hu⟩
      apply Subtype.ext; apply Subtype.ext
      change Ideal.span {α.val} = Ideal.span {β.val}
      have hαβ : α.val = (u : mainOrder K (𝒪[K] × 𝒪[K]) n) * β.val :=
        congrArg SplitRepOfType.val hu.symm
      rw [← mem_principalGenerators_iff, hαβ, unit_mul_mem_principalGenerators_iff,
        mem_principalGenerators_iff]
  refine Equiv.ofBijective qMap ⟨?_, ?_⟩
  · intro q₁ q₂ hEq
    induction q₁ using Quotient.inductionOn' with | h α =>
    induction q₂ using Quotient.inductionOn' with | h β =>
    have hspan : (toIdeal α).1 = (toIdeal β).1 := congrArg Subtype.val hEq
    have hα : α.val ∈ principalGenerators (toIdeal α).1.1 := mem_principalGenerators_iff.mpr rfl
    have hβ : β.val ∈ principalGenerators (toIdeal α).1.1 :=
      mem_principalGenerators_iff.mpr (congrArg Subtype.val hspan).symm
    obtain ⟨u, hu, _⟩ :=
      split_existsUnique_unit_mul_eq_of_mem_principalGenerators (toIdeal α).1 hβ hα
    exact Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨u, SplitRepOfType.ext hu⟩)
  · rintro ⟨I, hI⟩
    let α₀ := (principalGenerators_nonempty I).some
    have hα₀ : α₀ ∈ principalGenerators I.1 := (principalGenerators_nonempty I).some_mem
    refine ⟨Quotient.mk'' ⟨α₀, mem_splitRepsOfType_iff.mpr ⟨I, hI, hα₀⟩⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (mem_principalGenerators_iff.mp hα₀))

end SplitFibers

/-! ### Part 3: Uniformizer factorization and equivariant orbit-index lemmas -/

section OrbitIndexLemmas

private lemma addVal_unit_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (u : Rˣ) :
    IsDiscreteValuationRing.addVal R (u : R) = 0 := by
  have h : IsDiscreteValuationRing.addVal R (u : R) +
      IsDiscreteValuationRing.addVal R (↑u⁻¹ : R) = 0 := by
    rw [← IsDiscreteValuationRing.addVal_mul, Units.mul_inv, IsDiscreteValuationRing.addVal_one]
  exact (add_eq_zero.mp h).1

/-- In a discrete valuation ring `R` with uniformizer `p`, `addVal R z = k` iff `z = u * p ^ k` for
some unit `u : Rˣ`. -/
theorem dvr_addVal_eq_coe_iff_exists_unit_mul_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {p : R} (hp : Irreducible p) {z : R} {k : ℕ} :
    IsDiscreteValuationRing.addVal R z = (k : ℕ∞) ↔ ∃ u : Rˣ, z = (u : R) * p ^ k := by
  constructor
  · intro hz
    have hpk : IsDiscreteValuationRing.addVal R (p ^ k) = (k : ℕ∞) := hp.addVal_pow k
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp (hpk.trans_le hz.symm.le)
    obtain ⟨b, hb⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp (hz.trans_le hpk.symm.le)
    have hab : a * b = 1 := mul_left_cancel₀ (pow_ne_zero k hp.ne_zero) <| by
      calc p ^ k * (a * b) = (p ^ k * a) * b := (mul_assoc _ _ _).symm
        _ = p ^ k * 1 := by rw [← hb, mul_one]
    exact ⟨Units.mkOfMulEqOne a b hab, mul_comm _ _⟩
  · rintro ⟨u, rfl⟩
    rw [IsDiscreteValuationRing.addVal_mul, addVal_unit_eq_zero u, zero_add, hp.addVal_pow]

/-- If an injective group homomorphism `φ : U →* V` intertwines a `U`-action on `X` with left
multiplication on `V` via `e : X ≃ V`, then `Nat.card (X / U) = φ.range.index`. -/
theorem natCard_orbitRelQuotient_eq_range_index {U V X : Type*} [Group U] [Group V]
    [MulAction U X] (φ : U →* V) (hφ : Function.Injective φ) (e : X ≃ V)
    (he : ∀ (u : U) (x : X), e (u • x) = φ u * e x) :
    Nat.card (MulAction.orbitRel.Quotient U X) = φ.range.index := by
  let φEquiv : U ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h ↦ hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let eOrb := (TauCeti.MulAction.orbitRelQuotientCongr φEquiv e he).trans
    (MulAction.equivSubgroupOrbitsQuotientGroup (1 : V) φ.range)
  rw [Nat.card_congr eOrb, Subgroup.index_eq_card]

/-- For `m ≤ n`, the image of `(mainOrder K O₀ n)ˣ` inside `(mainOrder K O₀ m)ˣ` has subgroup
index equal to `(mainOrderUnitSubgroup K O₀ n).relIndex (mainOrderUnitSubgroup K O₀ m)`. -/
theorem inclusion_units_range_index_eq_relIndex {K O₀ : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀]
    {m n : ℕ} (hmn : m ≤ n) :
    (Units.map (Subalgebra.inclusion (mainOrder_antitone K O₀ hmn)).toMonoidHom).range.index =
      (mainOrderUnitSubgroup K O₀ n).relIndex (mainOrderUnitSubgroup K O₀ m) := by
  let ψ : (mainOrder K O₀ m)ˣ →* O₀ˣ := Units.map (mainOrder K O₀ m).val.toMonoidHom
  have hψ_inj : Function.Injective ψ := fun a b h ↦
    Units.ext (Subtype.ext (congrArg Units.val h))
  let ψHom : (mainOrder K O₀ m)ˣ →* mainOrderUnitSubgroup K O₀ m :=
    { toFun := fun v ↦ ⟨ψ v, mem_mainOrderUnitSubgroup_iff.mpr ⟨v, rfl⟩⟩
      map_one' := Subtype.ext ψ.map_one
      map_mul' := fun a b ↦ Subtype.ext (ψ.map_mul a b) }
  have hsurj : Function.Surjective ψHom := fun ⟨_, hu⟩ ↦ by
    rcases mem_mainOrderUnitSubgroup_iff.mp hu with ⟨v, rfl⟩; exact ⟨v, rfl⟩
  let Hsub := (mainOrderUnitSubgroup K O₀ n).subgroupOf (mainOrderUnitSubgroup K O₀ m)
  have hcomap :
      (Units.map (Subalgebra.inclusion (mainOrder_antitone K O₀ hmn)).toMonoidHom).range =
        Hsub.comap ψHom := by
    ext v
    rw [MonoidHom.mem_range, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    change (∃ u : (mainOrder K O₀ n)ˣ, _) ↔ ψ v ∈ mainOrderUnitSubgroup K O₀ n
    rw [mem_mainOrderUnitSubgroup_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rw [← hu]; rfl⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, hψ_inj (by rw [← hu]; rfl)⟩⟩
  rw [hcomap, Subgroup.index_comap_of_surjective Hsub hsurj, Subgroup.relIndex]

/-- Multiplying any element of `mainOrder K O₀ (n - d)` by `p ^ d` (`d ≤ n`) lands in
`mainOrder K O₀ n`. -/
theorem mul_uniformizer_pow_mem_mainOrder {K O₀ : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀]
    (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) {p : 𝒪[K]} (hp : Irreducible p)
    {n d : ℕ} (hd : d ≤ n) {z : O₀} (hz : z ∈ mainOrder K O₀ (n - d)) :
    z * algebraMap 𝒪[K] O₀ (p ^ d) ∈ mainOrder K O₀ n := by
  obtain ⟨⟨a, b⟩, hdecomp, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp (n - d) z).mp hz
  have hrew : z * algebraMap 𝒪[K] O₀ (p ^ d) =
      algebraMap 𝒪[K] O₀ (a * p ^ d) + algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen := by
    have hpow : (b * p ^ (n - d)) * p ^ d = b * p ^ n := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
    calc
      z * algebraMap 𝒪[K] O₀ (p ^ d)
          = algebraMap 𝒪[K] O₀ a * algebraMap 𝒪[K] O₀ (p ^ d) +
              (algebraMap 𝒪[K] O₀ (b * p ^ (n - d)) * algebraMap 𝒪[K] O₀ (p ^ d)) * pb.gen := by
            rw [hdecomp]; ring
      _ = algebraMap 𝒪[K] O₀ (a * p ^ d) + algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen := by
            rw [← map_mul, ← map_mul, hpow]
  rw [mem_mainOrder_iff_exists_unique pb hdim hp n]
  exact ⟨(a * p ^ d, b), hrew, fun ⟨a', b'⟩ h' ↦
    Prod.ext (mainOrder_coords_eq pb hdim hp n (h'.symm.trans hrew)).1
      (mainOrder_coords_eq pb hdim hp n (h'.symm.trans hrew)).2⟩

end OrbitIndexLemmas

end Papers.arxiv_2402_08007
