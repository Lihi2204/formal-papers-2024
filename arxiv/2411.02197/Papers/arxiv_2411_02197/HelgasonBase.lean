module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2411_02197.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Helgason's Representation, Superset Monotonization, and Base Polyhedron Integrality

This module formalizes Helgason's matroid quotient representation for integer-valued polymatroid
functions, superset-infimum monotonization of submodular set functions, and nonemptiness together
with unconditional vertex integrality of the nonnegative base polyhedron $B(\varphi)$ from
Sections 2 and 3.2 of Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Balázs Maga,
and Tamás Schwarcz, *Matroid Products via Submodular Coupling* (`arXiv:2411.02197v3`), under
standard Lean axioms.

## Main declarations

* `helgasonMatroid`, `helgasonMatroid_rk_preimage`, `exists_matroid_rk_preimage_nat`,
  `exists_matroid_rk_preimage`: Helgason's representation of integer-valued polymatroid functions
  as preimage ranks of finite matroids.
* `monotonize`, `monotone_monotonize`, `isSubmodular_monotonize`, `isIntValued_monotonize`:
  superset-infimum monotonization $\varphi(Z) = \min\{b(Z') \mid Z' \supseteq Z\}$ preserving
  submodularity and integer-valuedness on finite ground sets.
* `posBasePolyhedron_nonempty_iff`, `posBasePolyhedron_nonempty`,
  `posBasePolyhedron_nonempty_of_map_empty`, `posBasePolyhedron_nonempty_of_nonempty`,
  `posBasePolyhedron_eq_empty_of_isEmpty`,
  `exists_isEmpty_nonneg_submodular_posBasePolyhedron_empty`,
  `posBasePolyhedron_extremePoints_int`, `exists_int_mem_posBasePolyhedron`: nonemptiness
  characterization and extreme-point integrality for the nonnegative base polyhedron $B(\varphi)$.

## Source correspondence

In `coupling_aic.tex` (`arXiv:2411.02197v3`):
* Proposition 2.1 (`\label{prop:helgason}`): `helgasonMatroid`,
  `helgasonMatroid_rk_preimage`, `exists_matroid_rk_preimage_nat`, `exists_matroid_rk_preimage`.
* Proposition 2.2 (`\label{prop:empty}`): `posBasePolyhedron_nonempty_iff`,
  `posBasePolyhedron_nonempty`, `posBasePolyhedron_nonempty_of_map_empty`,
  `posBasePolyhedron_nonempty_of_nonempty`, `posBasePolyhedron_eq_empty_of_isEmpty`,
  `exists_isEmpty_nonneg_submodular_posBasePolyhedron_empty`,
  `posBasePolyhedron_extremePoints_int`, `exists_int_mem_posBasePolyhedron`.
* Claim 3.5 (`\label{cl:inc}`): `monotonize`, `monotone_monotonize`,
  `isSubmodular_monotonize`.

See `README.md#formalization-notes` for the empty-ground-set boundary condition in
Proposition 2.2 (`\label{prop:empty}`).
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function

/-! ### 1. Helgason's Matroid Representation -/

section Helgason
universe u
variable {S : Type u}

private noncomputable def helgasonRankFn (φ : Set S → ℕ)
    (Z : Set (Σ e : S, Fin (φ {e}))) : ℕ :=
  sInf ((fun A : Set S ↦ φ A + (Z \ (Sigma.fst ⁻¹' A)).ncard) '' univ)

private lemma helgasonRankFn_le (φ : Set S → ℕ) (Z : Set (Σ e : S, Fin (φ {e}))) (A : Set S) :
    helgasonRankFn φ Z ≤ φ A + (Z \ (Sigma.fst ⁻¹' A)).ncard :=
  Nat.sInf_le ⟨A, mem_univ A, rfl⟩

private lemma exists_helgasonRankFn_eq (φ : Set S → ℕ) (Z : Set (Σ e : S, Fin (φ {e}))) :
    ∃ A : Set S, helgasonRankFn φ Z = φ A + (Z \ (Sigma.fst ⁻¹' A)).ncard := by
  obtain ⟨A, _, hA⟩ := Nat.sInf_mem
    (⟨_, ∅, mem_univ ∅, rfl⟩ :
      ((fun A : Set S ↦ φ A + (Z \ (Sigma.fst ⁻¹' A)).ncard) '' univ).Nonempty)
  exact ⟨A, hA.symm⟩

private lemma nat_submodular_union_finset_le {φ : Set S → ℕ} (hsub : TauCeti.IsSubmodular φ)
    (A : Set S) (D : Finset S) :
    φ (A ∪ (D : Set S)) ≤ φ A + ∑ e ∈ D, φ {e} := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D' he ih =>
    have hstep : A ∪ ((insert e D' : Finset S) : Set S) = (A ∪ (D' : Set S)) ∪ {e} := by
      ext x; simp [or_comm]
    have hle : φ ((A ∪ (D' : Set S)) ∪ {e}) + φ ((A ∪ (D' : Set S)) ∩ {e}) ≤
        φ (A ∪ (D' : Set S)) + φ {e} := hsub.apply (A ∪ (D' : Set S)) {e}
    rw [hstep, Finset.sum_insert he]
    omega

private lemma isMatroidRankOn_helgasonRankFn [Finite S] {φ : Set S → ℕ} (h0 : φ ∅ = 0)
    (hsub : TauCeti.IsSubmodular φ) :
    Matroid.IsMatroidRankOn univ (helgasonRankFn φ) := by
  refine ⟨Nat.eq_zero_of_le_zero ((helgasonRankFn_le φ ∅ ∅).trans_eq (by simp [h0])), ?_, ?_⟩
  · intro Z _ p _
    constructor
    · obtain ⟨B, hB⟩ := exists_helgasonRankFn_eq φ (insert p Z)
      have hle := helgasonRankFn_le φ Z B
      have hcard := ncard_le_ncard (sdiff_subset_sdiff_left (subset_insert p Z))
        (toFinite (insert p Z \ (Sigma.fst ⁻¹' B)))
      omega
    · obtain ⟨A, hA⟩ := exists_helgasonRankFn_eq φ Z
      have hle := helgasonRankFn_le φ (insert p Z) A
      have hsdiff : insert p Z \ (Sigma.fst ⁻¹' A) ⊆ insert p (Z \ (Sigma.fst ⁻¹' A)) :=
        fun q hq ↦ hq.1.elim (fun h ↦ h.symm ▸ mem_insert p _)
          (fun hZ ↦ mem_insert_of_mem p ⟨hZ, hq.2⟩)
      have hcard := (ncard_le_ncard hsdiff (toFinite _)).trans
        (ncard_insert_le p (Z \ (Sigma.fst ⁻¹' A)))
      omega
  · intro Z₁ _ Z₂ _
    obtain ⟨A₁, hA₁⟩ := exists_helgasonRankFn_eq φ Z₁
    obtain ⟨A₂, hA₂⟩ := exists_helgasonRankFn_eq φ Z₂
    set P₁ : Set (Σ e : S, Fin (φ {e})) := Sigma.fst ⁻¹' A₁
    set P₂ : Set (Σ e : S, Fin (φ {e})) := Sigma.fst ⁻¹' A₂
    have hle₁ : helgasonRankFn φ (Z₁ ∩ Z₂) ≤ φ (A₁ ∩ A₂) + ((Z₁ ∩ Z₂) \ (P₁ ∩ P₂)).ncard :=
      helgasonRankFn_le φ (Z₁ ∩ Z₂) (A₁ ∩ A₂)
    have hle₂ : helgasonRankFn φ (Z₁ ∪ Z₂) ≤ φ (A₁ ∪ A₂) + ((Z₁ ∪ Z₂) \ (P₁ ∪ P₂)).ncard :=
      helgasonRankFn_le φ (Z₁ ∪ Z₂) (A₁ ∪ A₂)
    have hφsub : φ (A₁ ∪ A₂) + φ (A₁ ∩ A₂) ≤ φ A₁ + φ A₂ := hsub.apply A₁ A₂
    have hU : (Z₁ ∩ Z₂) \ (P₁ ∩ P₂) ⊆ (Z₁ \ P₁) ∪ (Z₂ \ P₂) := fun z hz ↦ by
      by_cases hz₁ : z ∈ P₁
      · exact Or.inr ⟨hz.1.2, fun hz₂ ↦ hz.2 ⟨hz₁, hz₂⟩⟩
      · exact Or.inl ⟨hz.1.1, hz₁⟩
    have hV : (Z₁ ∪ Z₂) \ (P₁ ∪ P₂) ⊆ (Z₁ \ P₁) ∪ (Z₂ \ P₂) := fun z hz ↦
      hz.1.elim (fun h ↦ Or.inl ⟨h, fun hp ↦ hz.2 (Or.inl hp)⟩)
        (fun h ↦ Or.inr ⟨h, fun hp ↦ hz.2 (Or.inr hp)⟩)
    have hUV : ((Z₁ ∩ Z₂) \ (P₁ ∩ P₂)) ∩ ((Z₁ ∪ Z₂) \ (P₁ ∪ P₂)) ⊆
        (Z₁ \ P₁) ∩ (Z₂ \ P₂) :=
      fun z hz ↦ ⟨⟨hz.1.1.1, fun hp ↦ hz.2.2 (Or.inl hp)⟩,
        ⟨hz.1.1.2, fun hp ↦ hz.2.2 (Or.inr hp)⟩⟩
    have hcard : ((Z₁ ∩ Z₂) \ (P₁ ∩ P₂)).ncard + ((Z₁ ∪ Z₂) \ (P₁ ∪ P₂)).ncard ≤
        (Z₁ \ P₁).ncard + (Z₂ \ P₂).ncard := by
      rw [← ncard_inter_add_ncard_union _ _ (toFinite _) (toFinite _),
        ← ncard_inter_add_ncard_union (Z₁ \ P₁) (Z₂ \ P₂) (toFinite _) (toFinite _)]
      exact add_le_add (ncard_le_ncard hUV (toFinite _))
        (ncard_le_ncard (union_subset hU hV) (toFinite _))
    omega

/-- Helgason's finite matroid on $\Sigma_{e \in S} \mathrm{Fin}(\varphi(\{e\}))$ associated with a
normalized submodular set function $\varphi \colon 2^S \to \mathbb{N}$. -/
noncomputable def helgasonMatroid [Finite S] (φ : Set S → ℕ) (h0 : φ ∅ = 0)
    (hsub : TauCeti.IsSubmodular φ) : Matroid (Σ e : S, Fin (φ {e})) :=
  Matroid.ofSubmodularRank finite_univ (helgasonRankFn φ) (isMatroidRankOn_helgasonRankFn h0 hsub)

@[simp] lemma helgasonMatroid_ground [Finite S] (φ : Set S → ℕ) (h0 : φ ∅ = 0)
    (hsub : TauCeti.IsSubmodular φ) : (helgasonMatroid φ h0 hsub).E = univ := by rfl

/-- The Helgason matroid on a finite ground set $S$ is finite. -/
instance instFiniteHelgasonMatroid [Finite S] (φ : Set S → ℕ) (h0 : φ ∅ = 0)
    (hsub : TauCeti.IsSubmodular φ) : (helgasonMatroid φ h0 hsub).Finite :=
  ⟨finite_univ⟩

/-- The preimage rank of `helgasonMatroid` along `Sigma.fst` recovers $\varphi(X)$ for every
subset $X \subseteq S$ whenever $\varphi$ is monotone. -/
theorem helgasonMatroid_rk_preimage [Finite S] {φ : Set S → ℕ} (h0 : φ ∅ = 0)
    (hmono : Monotone φ) (hsub : TauCeti.IsSubmodular φ) (X : Set S) :
    (helgasonMatroid φ h0 hsub).rk (Sigma.fst ⁻¹' X) = φ X := by
  classical
  let _ := Fintype.ofFinite S
  rw [helgasonMatroid, Matroid.ofSubmodularRank_rk_eq (subset_univ _)]
  refine le_antisymm (by simpa using helgasonRankFn_le φ (Sigma.fst ⁻¹' X) X) ?_
  obtain ⟨A, hA⟩ := exists_helgasonRankFn_eq φ (Sigma.fst ⁻¹' X)
  rw [hA]
  let D : Finset S := (X \ A).toFinset
  have hsigma : ((Sigma.fst : (Σ e : S, Fin (φ {e})) → S) ⁻¹' X) \ (Sigma.fst ⁻¹' A) =
      ((D.sigma fun e ↦ (Finset.univ : Finset (Fin (φ {e})))) : Set _) := by
    ext p; simp [D]
  have hncard : (((Sigma.fst : (Σ e : S, Fin (φ {e})) → S) ⁻¹' X) \ (Sigma.fst ⁻¹' A)).ncard =
      ∑ e ∈ D, φ {e} := by
    rw [hsigma, Set.ncard_coe_finset, Finset.card_sigma]; simp
  have hXsub : X ⊆ A ∪ (D : Set S) := fun e he ↦ by
    by_cases heA : e ∈ A
    · exact Or.inl heA
    · exact Or.inr (by simp [D, he, heA])
  rw [hncard]
  exact (hmono hXsub).trans (nat_submodular_union_finset_le hsub A D)

/-- Helgason's representation for $\mathbb{N}$-valued polymatroid set functions: every monotone
submodular function $\varphi \colon 2^S \to \mathbb{N}$ with $\varphi(\emptyset) = 0$ on a finite
ground set $S$ is the preimage rank of a finite matroid $M$ with $M.E = \mathrm{univ}$. -/
theorem exists_matroid_rk_preimage_nat [Finite S] {φ : Set S → ℕ} (h0 : φ ∅ = 0)
    (hmono : Monotone φ) (hsub : TauCeti.IsSubmodular φ) :
    ∃ (S' : Type u) (_ : Fintype S') (M : Matroid S') (_ : M.Finite) (θ : S' → S),
      M.E = univ ∧ ∀ X : Set S, M.rk (θ ⁻¹' X) = φ X := by
  let _ := Fintype.ofFinite S
  exact ⟨Σ e : S, Fin (φ {e}), inferInstance, helgasonMatroid φ h0 hsub, inferInstance, Sigma.fst,
    rfl, helgasonMatroid_rk_preimage h0 hmono hsub⟩

/-- Helgason's representation for real-valued integer polymatroid set functions: every
integer-valued polymatroid function $\varphi \colon 2^S \to \mathbb{R}$ on a finite ground set $S$
arises as $X \mapsto r(\theta^{-1}(X))$ for a finite matroid $M = (S', r)$ and a map
$\theta \colon S' \to S$. -/
theorem exists_matroid_rk_preimage [Finite S] {φ : Set S → ℝ} (hφ : IsPolymatroidSetFn φ)
    (hint : IsIntValued φ) :
    ∃ (S' : Type u) (_ : Fintype S') (M : Matroid S') (_ : M.Finite) (θ : S' → S),
      M.E = univ ∧ ∀ X : Set S, (M.rk (θ ⁻¹' X) : ℝ) = φ X := by
  obtain ⟨hφ0, hφmono, hφsub⟩ := isPolymatroidSetFn_iff.mp hφ
  let φNat : Set S → ℕ := fun X ↦ ⌊φ X⌋₊
  have hcast : ∀ X : Set S, (φNat X : ℝ) = φ X := fun X ↦ by
    obtain ⟨n, hn⟩ := isIntValued_iff.mp hint X
    have hn0 : 0 ≤ n := by exact_mod_cast hn ▸ hφ.nonneg X
    lift n to ℕ using hn0
    simp [φNat, hn]
  have h0 : φNat ∅ = 0 := Nat.cast_eq_zero.mp ((hcast ∅).trans hφ0)
  have hmono : Monotone φNat := fun X Y hXY ↦
    Nat.cast_le.mp ((hcast X).trans_le ((hφmono hXY).trans_eq (hcast Y).symm))
  have hsub : TauCeti.IsSubmodular φNat := by
    rw [TauCeti.isSubmodular_def]
    intro X Y
    have h' : ((φNat (X ∪ Y) + φNat (X ∩ Y) : ℕ) : ℝ) ≤ ((φNat X + φNat Y : ℕ) : ℝ) := by
      push_cast; rw [hcast, hcast, hcast, hcast]; exact hφsub.apply X Y
    exact Nat.cast_le.mp h'
  obtain ⟨S', hft, M, hfin, θ, hE, hrk⟩ := exists_matroid_rk_preimage_nat h0 hmono hsub
  exact ⟨S', hft, M, hfin, θ, hE, fun X ↦ by rw [hrk X, hcast X]⟩

end Helgason

/-! ### 2. Superset Monotonization of Set Functions -/

section Monotonize
variable {α : Type*}

/-- Superset-infimum monotonization $\varphi(Z) = \inf\{b(Z') \mid Z' \supseteq Z\}$ of a real set
function $b \colon 2^\alpha \to \mathbb{R}$. -/
noncomputable def monotonize (b : Set α → ℝ) (Z : Set α) : ℝ :=
  sInf (b '' {Z' : Set α | Z ⊆ Z'})

lemma monotonize_def (b : Set α → ℝ) (Z : Set α) :
    monotonize b Z = sInf (b '' {Z' : Set α | Z ⊆ Z'}) := by rfl

/-- On a finite ground type, `monotonize b Z` is bounded above by `b Z'` for every superset
`Z' ⊇ Z`. -/
theorem monotonize_le_of_subset [Finite α] (b : Set α → ℝ) {Z Z' : Set α} (h : Z ⊆ Z') :
    monotonize b Z ≤ b Z' :=
  csInf_le ({Z'' : Set α | Z ⊆ Z''}.toFinite.image b).bddBelow ⟨Z', h, rfl⟩

/-- On a finite ground type, `monotonize b Z ≤ b Z` for every subset `Z`. -/
theorem monotonize_le_self [Finite α] (b : Set α → ℝ) (Z : Set α) :
    monotonize b Z ≤ b Z :=
  monotonize_le_of_subset b Subset.rfl

/-- On a finite ground type, `monotonize b Z` is attained at some superset `Z' ⊇ Z`. -/
theorem exists_superset_monotonize_eq [Finite α] (b : Set α → ℝ) (Z : Set α) :
    ∃ Z' : Set α, Z ⊆ Z' ∧ monotonize b Z = b Z' := by
  have hfin : (b '' {Z' : Set α | Z ⊆ Z'}).Finite := ({Z' : Set α | Z ⊆ Z'}.toFinite).image b
  have hne : (b '' {Z' : Set α | Z ⊆ Z'}).Nonempty := ⟨b Z, Z, Subset.rfl, rfl⟩
  obtain ⟨Z', hZ', heq⟩ := hfin.isClosed.csInf_mem hne hfin.bddBelow
  exact ⟨Z', hZ', heq.symm⟩

/-- Greatest-lower-bound characterization of `monotonize b Z` on a finite ground type. -/
theorem le_monotonize_iff [Finite α] {b : Set α → ℝ} {Z : Set α} {c : ℝ} :
    c ≤ monotonize b Z ↔ ∀ Z' : Set α, Z ⊆ Z' → c ≤ b Z' := by
  refine ⟨fun hc Z' hZ' ↦ hc.trans (monotonize_le_of_subset b hZ'), fun h ↦ ?_⟩
  obtain ⟨Z', hZ', heq⟩ := exists_superset_monotonize_eq b Z
  exact heq ▸ h Z' hZ'

@[simp] lemma monotonize_univ (b : Set α → ℝ) : monotonize b univ = b univ := by
  have hset : {Z' : Set α | univ ⊆ Z'} = {univ} := by ext Z'; simp [univ_subset_iff]
  rw [monotonize_def, hset, image_singleton, csInf_singleton]

/-- Superset monotonization produces an increasing set function on any finite ground type. -/
theorem monotone_monotonize [Finite α] (b : Set α → ℝ) : Monotone (monotonize b) := by
  intro Z₁ Z₂ h₁₂
  obtain ⟨Z₂', hZ₂', heq⟩ := exists_superset_monotonize_eq b Z₂
  exact heq ▸ monotonize_le_of_subset b (h₁₂.trans hZ₂')

/-- Superset monotonization preserves submodularity on any finite ground type. -/
theorem isSubmodular_monotonize [Finite α] {b : Set α → ℝ} (hb : TauCeti.IsSubmodular b) :
    TauCeti.IsSubmodular (monotonize b) := by
  rw [TauCeti.isSubmodular_def]
  intro Z₁ Z₂
  obtain ⟨Z₁', hZ₁', heq₁⟩ := exists_superset_monotonize_eq b Z₁
  obtain ⟨Z₂', hZ₂', heq₂⟩ := exists_superset_monotonize_eq b Z₂
  have hle_union := monotonize_le_of_subset b (union_subset_union hZ₁' hZ₂')
  have hle_inter := monotonize_le_of_subset b (inter_subset_inter hZ₁' hZ₂')
  linarith [hb.apply Z₁' Z₂']

/-- Superset monotonization preserves integer-valuedness on any finite ground type. -/
theorem isIntValued_monotonize [Finite α] {b : Set α → ℝ} (hb : IsIntValued b) :
    IsIntValued (monotonize b) := by
  rw [isIntValued_iff]
  intro Z
  obtain ⟨Z', _, heq⟩ := exists_superset_monotonize_eq b Z
  obtain ⟨n, hn⟩ := isIntValued_iff.mp hb Z'
  exact ⟨n, heq.trans hn⟩

end Monotonize

/-! ### 3. Nonemptiness and Extreme-Point Integrality of the Base Polyhedron -/

section BasePolyhedron

private noncomputable def dilworthPolymatroid {S : Type*} [DecidableEq S] (φ : Set S → ℝ)
    (A : Finset S) : ℝ :=
  if A = ∅ then 0 else monotonize φ (A : Set S)

private lemma isPolymatroidFn_dilworthPolymatroid {S : Type*} [Finite S] [DecidableEq S]
    {φ : Set S → ℝ} (hnonneg : ∀ X, 0 ≤ φ X) (hsub : TauCeti.IsSubmodular φ) :
    IsPolymatroidFn (dilworthPolymatroid φ) := by
  have hmono_nonneg : ∀ X : Set S, 0 ≤ monotonize φ X := fun X ↦
    le_monotonize_iff.mpr fun Z' _ ↦ hnonneg Z'
  refine ⟨by simp [dilworthPolymatroid], ?_, ?_⟩
  · intro A B hAB
    by_cases hA : A = ∅ <;> by_cases hB : B = ∅
    · simp [dilworthPolymatroid, hA, hB]
    · simp [dilworthPolymatroid, hA, hB, hmono_nonneg (B : Set S)]
    · exact absurd (Finset.subset_empty.mp (hB ▸ hAB)) hA
    · simp [dilworthPolymatroid, hA, hB, monotone_monotonize φ (Finset.coe_subset.mpr hAB)]
  · rw [TauCeti.isSubmodular_def]
    intro A B
    change dilworthPolymatroid φ (A ∪ B) + dilworthPolymatroid φ (A ∩ B) ≤
      dilworthPolymatroid φ A + dilworthPolymatroid φ B
    by_cases hAB : A ⊆ B
    · rw [Finset.union_eq_right.mpr hAB, Finset.inter_eq_left.mpr hAB, add_comm]
    by_cases hBA : B ⊆ A
    · rw [Finset.union_eq_left.mpr hBA, Finset.inter_eq_right.mpr hBA]
    have hA : A ≠ ∅ := fun h ↦ hAB (h ▸ Finset.empty_subset B)
    have hB : B ≠ ∅ := fun h ↦ hBA (h ▸ Finset.empty_subset A)
    have hU : A ∪ B ≠ ∅ := by simp [hA]
    have hm : monotonize φ ((A : Set S) ∪ (B : Set S)) +
        monotonize φ ((A : Set S) ∩ (B : Set S)) ≤
      monotonize φ (A : Set S) + monotonize φ (B : Set S) :=
      (isSubmodular_monotonize hsub).apply (A : Set S) (B : Set S)
    rw [← Finset.coe_union, ← Finset.coe_inter] at hm
    simp only [dilworthPolymatroid, hU, hA, hB, ↓reduceIte]
    split_ifs with hI
    · linarith [hmono_nonneg ((A ∩ B : Finset S) : Set S)]
    · exact hm

section FintypeBasePolyhedron
variable {S : Type*} [Fintype S]

private lemma dilworthPolymatroid_univ_eq [DecidableEq S] {φ : Set S → ℝ}
    (hne : Nonempty S ∨ φ ∅ = 0) :
    dilworthPolymatroid φ Finset.univ = φ univ := by
  dsimp only [dilworthPolymatroid]
  split_ifs with huniv
  · have hisEmpty : IsEmpty S := Finset.univ_eq_empty_iff.mp huniv
    rcases hne with ⟨⟨e⟩⟩ | h0
    · exact hisEmpty.elim e
    · rw [univ_eq_empty_iff.mpr hisEmpty, h0]
  · rw [Finset.coe_univ, monotonize_univ]

private lemma posBasePolyhedron_eq_basePolyhedron_dilworthPolymatroid [DecidableEq S]
    {φ : Set S → ℝ} (hnonneg : ∀ X, 0 ≤ φ X) (hsub : TauCeti.IsSubmodular φ)
    (hne : Nonempty S ∨ φ ∅ = 0) :
    posBasePolyhedron φ = basePolyhedron (dilworthPolymatroid φ) := by
  have hpoly := isPolymatroidFn_dilworthPolymatroid hnonneg hsub
  have huniv := dilworthPolymatroid_univ_eq (φ := φ) hne
  ext x
  rw [mem_posBasePolyhedron_iff, mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
  constructor
  · rintro ⟨hx0, hxtot, hxZ⟩
    refine ⟨fun A ↦ ?_, by simpa [weightSum_univ, huniv] using hxtot⟩
    dsimp only [dilworthPolymatroid]
    split_ifs with hA
    · simp [hA]
    · obtain ⟨W, hAW, hW⟩ := exists_superset_monotonize_eq φ (A : Set S)
      rw [hW, ← weightSum_coe_finset]
      exact (weightSum_mono hx0 hAW).trans (hxZ W)
  · intro hxB
    have hxP := hpoly.basePolyhedron_subset_polymatroid hxB
    rw [mem_polymatroid_iff, mem_extendedPolymatroid_iff] at hxP
    refine ⟨hxP.1, by rw [weightSum_univ, hxB.2, huniv], fun Z ↦ ?_⟩
    let A : Finset S := Z.toFinite.toFinset
    have hAZ : (A : Set S) = Z := Z.toFinite.coe_toFinset
    rw [← hAZ, weightSum_coe_finset]
    refine (hxP.2 A).trans ?_
    dsimp only [dilworthPolymatroid]
    split_ifs with hA
    · have hZ0 : Z = ∅ := by rw [← hAZ, hA]; simp
      rw [hAZ, hZ0]; exact hnonneg ∅
    · exact monotonize_le_self φ (A : Set S)

/-- When $S \neq \emptyset$ or $\varphi(\emptyset) = 0$, the nonnegative base polyhedron
$B(\varphi)$ of any nonnegative submodular set function $\varphi \colon 2^S \to \mathbb{R}_+$ is
nonempty. -/
theorem posBasePolyhedron_nonempty {φ : Set S → ℝ} (hnonneg : ∀ X, 0 ≤ φ X)
    (hsub : TauCeti.IsSubmodular φ) (hne : Nonempty S ∨ φ ∅ = 0) :
    (posBasePolyhedron φ).Nonempty := by
  classical
  have hpoly := isPolymatroidFn_dilworthPolymatroid hnonneg hsub
  rw [posBasePolyhedron_eq_basePolyhedron_dilworthPolymatroid hnonneg hsub hne]
  exact ⟨greedyVec (dilworthPolymatroid φ) (Fintype.equivFin S).symm,
    greedyVec_mem_basePolyhedron hpoly.map_empty hpoly.submodular (Fintype.equivFin S).symm⟩

/-- Exact nonemptiness criterion for the nonnegative base polyhedron $B(\varphi)$ of a nonnegative
submodular set function $\varphi \colon 2^S \to \mathbb{R}_+$: $B(\varphi) \neq \emptyset$ if and
only if $S \neq \emptyset$ or $\varphi(\emptyset) = 0$. -/
theorem posBasePolyhedron_nonempty_iff {φ : Set S → ℝ} (hnonneg : ∀ X, 0 ≤ φ X)
    (hsub : TauCeti.IsSubmodular φ) :
    (posBasePolyhedron φ).Nonempty ↔ Nonempty S ∨ φ ∅ = 0 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, posBasePolyhedron_nonempty hnonneg hsub⟩
  by_cases hS : Nonempty S
  · exact Or.inl hS
  · rw [not_nonempty_iff] at hS
    have huniv : (univ : Set S) = ∅ := univ_eq_empty_iff.mpr hS
    have hsum : weightSum x univ = 0 := by simp
    exact Or.inr (huniv ▸ (mem_posBasePolyhedron_iff.mp hx).2.1.symm.trans hsum)

/-- Whenever $\varphi(\emptyset) = 0$, any nonnegative submodular function $\varphi$ on a finite
ground set $S$ (possibly empty) has a nonempty base polyhedron $B(\varphi)$. -/
theorem posBasePolyhedron_nonempty_of_map_empty {φ : Set S → ℝ} (hnonneg : ∀ X, 0 ≤ φ X)
    (hsub : TauCeti.IsSubmodular φ) (h0 : φ ∅ = 0) :
    (posBasePolyhedron φ).Nonempty :=
  posBasePolyhedron_nonempty hnonneg hsub (Or.inr h0)

/-- On any nonempty finite ground set $S$, every nonnegative submodular function $\varphi$ has a
nonempty base polyhedron $B(\varphi)$. -/
theorem posBasePolyhedron_nonempty_of_nonempty [Nonempty S] {φ : Set S → ℝ}
    (hnonneg : ∀ X, 0 ≤ φ X) (hsub : TauCeti.IsSubmodular φ) :
    (posBasePolyhedron φ).Nonempty :=
  posBasePolyhedron_nonempty hnonneg hsub (Or.inl ‹Nonempty S›)

/-- Empty-ground-set boundary case: when $S$ is empty and $\varphi(\emptyset) = 1$, $\varphi$ is
nonnegative and submodular yet $B(\varphi) = \emptyset$. -/
theorem posBasePolyhedron_eq_empty_of_isEmpty [IsEmpty S] {φ : Set S → ℝ} (h1 : φ ∅ = 1) :
    posBasePolyhedron φ = ∅ := by
  ext x
  simp only [mem_posBasePolyhedron_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ htot
  have huniv : (univ : Set S) = ∅ := univ_eq_empty_iff.mpr ‹IsEmpty S›
  rw [weightSum_univ, Finset.univ_eq_empty, Finset.sum_empty, huniv, h1] at htot
  norm_num at htot

private lemma extremePoints_basePolyhedron_int [DecidableEq S] {ψ : Finset S → ℝ} (h0 : ψ ∅ = 0)
    (hsub : TauCeti.IsSubmodular ψ) (hint : ∀ A : Finset S, ∃ n : ℤ, ψ A = n)
    {x : S → ℝ} (hx : x ∈ (basePolyhedron ψ).extremePoints ℝ) (u : S) :
    ∃ n : ℤ, x u = n := by
  classical
  obtain rfl : Classical.typeDecidableEq S = ‹DecidableEq S› := Subsingleton.elim _ _
  obtain ⟨hxB, hxext⟩ := mem_extremePoints.mp hx
  obtain ⟨hxEP, hxtot⟩ := mem_basePolyhedron_iff.mp hxB
  have htot : IsTightSet ψ x Finset.univ := isTightSet_iff.mpr hxtot
  let F := Finset.univ.filter (fun T : Finset S ↦ u ∈ T ∧ IsTightSet ψ x T)
  have hF : F.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ u, htot⟩⟩
  let Q : Finset S := F.inf' hF id
  obtain ⟨huQ, hQtight⟩ : u ∈ Q ∧ IsTightSet ψ x Q :=
    Finset.inf'_induction (p := fun T ↦ u ∈ T ∧ IsTightSet ψ x T) hF id
      (fun _ ⟨huA, hA⟩ _ ⟨huB, hB⟩ ↦ ⟨Finset.mem_inter.mpr ⟨huA, huB⟩, hA.inter hsub hxEP hB⟩)
      fun T hT ↦ (Finset.mem_filter.mp hT).2
  let G := Finset.univ.filter (fun T : Finset S ↦ u ∉ T ∧ IsTightSet ψ x T)
  let P : Finset S := G.biUnion id
  have hPtight : IsTightSet ψ x P :=
    isTightSet_biUnion h0 hsub hxEP G id fun T hT ↦ (Finset.mem_filter.mp hT).2.2
  have huP : u ∉ P := by
    simp only [P, G, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
    rintro ⟨T, ⟨huT, -⟩, huT'⟩
    exact huT huT'
  have hQP_singleton : ∀ v ∈ Q \ P, v = u := by
    intro v hv
    by_contra hvu
    obtain ⟨hvQ, hvP⟩ := Finset.mem_sdiff.mp hv
    have hsame : ∀ T : Finset S, IsTightSet ψ x T → (u ∈ T ↔ v ∈ T) := fun T hT ↦
      ⟨fun huT ↦ by
          have hQT : Q ⊆ T :=
            F.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ T, huT, hT⟩)
          exact hQT hvQ,
        fun hvT ↦ by
          by_contra huT
          exact hvP (Finset.subset_biUnion_of_mem id
            (Finset.mem_filter.mpr ⟨Finset.mem_univ T, huT, hT⟩) hvT)⟩
    let Bad := Finset.univ.filter (fun A : Finset S ↦ ¬ IsTightSet ψ x A)
    have hnot_singleton : ¬ IsTightSet ψ x {u} := fun htu ↦
      hvu (Finset.mem_singleton.mp ((hsame {u} htu).mp (Finset.mem_singleton_self u)))
    have hBad : Bad.Nonempty :=
      ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_singleton⟩⟩
    have hslack_pos : ∀ A ∈ Bad, 0 < ψ A - ∑ w ∈ A, x w := fun A hA ↦
      sub_pos.mpr (lt_of_le_of_ne (mem_extendedPolymatroid_iff.mp hxEP A)
        (mt isTightSet_iff.mpr (Finset.mem_filter.mp hA).2))
    let m : ℝ := Bad.inf' hBad (fun A ↦ ψ A - ∑ w ∈ A, x w)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hBad).mpr hslack_pos
    let ε : ℝ := m / 2
    have hε_pos : 0 < ε := half_pos hm_pos
    let δ : S → ℝ := fun w ↦ (if w = u then 1 else 0) - (if w = v then 1 else 0)
    have hδ_sum : ∀ A : Finset S,
        ∑ w ∈ A, δ w = (if u ∈ A then (1 : ℝ) else 0) - (if v ∈ A then 1 else 0) := fun A ↦ by
      simp [δ, Finset.sum_sub_distrib]
    have hmem_pm : ∀ s : ℝ, |s| ≤ ε → x + s • δ ∈ basePolyhedron ψ := fun s hs ↦ by
      rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
      refine ⟨fun A ↦ ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hδ_sum A]
        by_cases hAt : IsTightSet ψ x A
        · have heq_uv := hsame A hAt
          have hzero : (if u ∈ A then (1 : ℝ) else 0) - (if v ∈ A then 1 else 0) = 0 := by
            by_cases huA : u ∈ A
            · simp [huA, heq_uv.mp huA]
            · simp [huA, mt heq_uv.mpr huA]
          rw [hzero, mul_zero, add_zero, isTightSet_iff.mp hAt]
        · have hm_le : m ≤ ψ A - ∑ w ∈ A, x w :=
            Bad.inf'_le (fun B ↦ ψ B - ∑ w ∈ B, x w)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAt⟩)
          have hd_abs : |(if u ∈ A then (1 : ℝ) else 0) - (if v ∈ A then 1 else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          have hprod : s * ((if u ∈ A then (1 : ℝ) else 0) - (if v ∈ A then 1 else 0)) ≤ ε := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact (mul_le_mul hs hd_abs (abs_nonneg _) (le_of_lt hε_pos)).trans_eq (mul_one ε)
          linarith [show ε ≤ m by dsimp [ε]; linarith]
      · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hδ_sum Finset.univ, hxtot]
    have hx₁ : x + ε • δ ∈ basePolyhedron ψ := hmem_pm ε (by rw [abs_of_pos hε_pos])
    have hx₂ : x + (-ε) • δ ∈ basePolyhedron ψ :=
      hmem_pm (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    have hseg : x ∈ openSegment ℝ (x + ε • δ) (x + (-ε) • δ) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
    have hval := congrFun (hxext _ hx₁ _ hx₂ hseg).1 u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ, ↓reduceIte, Ne.symm hvu,
      sub_zero, mul_one] at hval
    linarith
  have hQ_eq : Q = insert u (Q ∩ P) := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_inter]
    refine ⟨fun hwQ ↦ ?_, fun h ↦ h.elim (fun hwu ↦ hwu ▸ huQ) And.left⟩
    by_cases hwP : w ∈ P
    · exact Or.inr ⟨hwQ, hwP⟩
    · exact Or.inl (hQP_singleton w (Finset.mem_sdiff.mpr ⟨hwQ, hwP⟩))
  have huQP : u ∉ Q ∩ P := fun h ↦ huP (Finset.mem_inter.mp h).2
  have hQP_tight : IsTightSet ψ x (Q ∩ P) := hQtight.inter hsub hxEP hPtight
  have hsumQ : ψ Q = x u + ψ (Q ∩ P) := by
    rw [← isTightSet_iff.mp hQtight, ← isTightSet_iff.mp hQP_tight]
    conv_lhs => rw [hQ_eq]
    rw [Finset.sum_insert huQP]
  obtain ⟨nQ, hnQ⟩ := hint Q
  obtain ⟨nQP, hnQP⟩ := hint (Q ∩ P)
  exact ⟨nQ - nQP, by push_cast; linarith⟩

/-- Every extreme point (vertex) of the nonnegative base polyhedron $B(\varphi)$ of an
integer-valued nonnegative submodular set function $\varphi \colon 2^S \to \mathbb{R}_+$ is
integer-valued. -/
theorem posBasePolyhedron_extremePoints_int {φ : Set S → ℝ} (hnonneg : ∀ X, 0 ≤ φ X)
    (hsub : TauCeti.IsSubmodular φ) (hint : IsIntValued φ)
    {x : S → ℝ} (hx : x ∈ (posBasePolyhedron φ).extremePoints ℝ) :
    ∀ e : S, ∃ n : ℤ, x e = n := by
  classical
  intro e
  have hne : Nonempty S ∨ φ ∅ = 0 := Or.inl ⟨e⟩
  rw [posBasePolyhedron_eq_basePolyhedron_dilworthPolymatroid hnonneg hsub hne] at hx
  have hpoly := isPolymatroidFn_dilworthPolymatroid hnonneg hsub
  have hint' : ∀ A : Finset S, ∃ n : ℤ, dilworthPolymatroid φ A = n := fun A ↦ by
    dsimp only [dilworthPolymatroid]
    split_ifs
    · exact ⟨0, by simp⟩
    · exact isIntValued_iff.mp (isIntValued_monotonize hint) (A : Set S)
  exact extremePoints_basePolyhedron_int hpoly.map_empty hpoly.submodular hint' hx e

/-- When $S \neq \emptyset$ or $\varphi(\emptyset) = 0$, any integer-valued nonnegative submodular
function $\varphi \colon 2^S \to \mathbb{R}_+$ admits an integer-valued vector in $B(\varphi)$. -/
theorem exists_int_mem_posBasePolyhedron {φ : Set S → ℝ} (hnonneg : ∀ X, 0 ≤ φ X)
    (hsub : TauCeti.IsSubmodular φ) (hint : IsIntValued φ) (hne : Nonempty S ∨ φ ∅ = 0) :
    ∃ x ∈ posBasePolyhedron φ, ∀ e : S, ∃ n : ℤ, x e = n := by
  classical
  have hpoly := isPolymatroidFn_dilworthPolymatroid hnonneg hsub
  let σ := (Fintype.equivFin S).symm
  refine ⟨greedyVec (dilworthPolymatroid φ) σ, ?_, fun e ↦ ?_⟩
  · rw [posBasePolyhedron_eq_basePolyhedron_dilworthPolymatroid hnonneg hsub hne]
    exact greedyVec_mem_basePolyhedron hpoly.map_empty hpoly.submodular σ
  · have hint' : ∀ A : Finset S, ∃ n : ℤ, dilworthPolymatroid φ A = n := fun A ↦ by
      dsimp only [dilworthPolymatroid]
      split_ifs
      · exact ⟨0, by simp⟩
      · exact isIntValued_iff.mp (isIntValued_monotonize hint) (A : Set S)
    obtain ⟨i, rfl⟩ := σ.surjective e
    rw [greedyVec_sigma]
    obtain ⟨n₁, hn₁⟩ := hint' (chainPrefix σ i.succ)
    obtain ⟨n₂, hn₂⟩ := hint' (chainPrefix σ i.castSucc)
    exact ⟨n₁ - n₂, by push_cast; linarith⟩

end FintypeBasePolyhedron

/-- Concrete counterexample on the empty ground set `Empty`: the constant function $\varphi \equiv
1$ is nonnegative, submodular, and integer-valued, yet $B(\varphi) = \emptyset$. -/
theorem exists_isEmpty_nonneg_submodular_posBasePolyhedron_empty :
    ∃ φ : Set Empty → ℝ,
      (∀ X, 0 ≤ φ X) ∧ TauCeti.IsSubmodular φ ∧ IsIntValued φ ∧ posBasePolyhedron φ = ∅ :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, (TauCeti.isSubmodular_def _).mpr fun _ _ ↦ le_rfl,
    isIntValued_iff.mpr fun _ ↦ ⟨1, by norm_num⟩, posBasePolyhedron_eq_empty_of_isEmpty rfl⟩

end BasePolyhedron

end Papers.arxiv_2411_02197
