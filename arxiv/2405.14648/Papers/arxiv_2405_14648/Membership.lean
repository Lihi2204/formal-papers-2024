module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. García-García, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "On ideals of affine semigroups and affine semigroups with maximal
   embedding dimension", arXiv:2405.14648, https://arxiv.org/abs/2405.14648. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14648.MED

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Apéry Sets and the Membership Problem for Simplicial Affine Semigroups

Formalizes Section 5 (`\section{Apery sets and the membership problem for affine semigroups}`,
lines 489–530) of García-García, Tapia-Ramos, and Vigneron-Tenorio
(`arXiv:2405.14648`).

## Main declarations

- `Papers.arxiv_2405_14648.iInter_aperySet_eq_filter_gammaBoxSet`: characterization of
  `\bigcap_\tau \mathrm{Ap}(S, m_\tau)` inside `gammaBoxSet S m_ray`.
- `Papers.arxiv_2405_14648.mem_iff_exists_rayCombo_add_aperySet`: ray-Apéry decomposition of
  elements of a non-trivial affine semigroup `S`.
- `Papers.arxiv_2405_14648.IsLinearlyIndependentRays`,
  `Papers.arxiv_2405_14648.IsSimplicial.isLinearlyIndependentRays`: `\mathbb{Q}`-linear
  independence of extremal ray multiplicities for full-dimensional simplicial affine semigroups.
- `Papers.arxiv_2405_14648.greedyRayBound`, `Papers.arxiv_2405_14648.sequentialGreedyAux`,
  `Papers.arxiv_2405_14648.sequentialGreedyBound`,
  `Papers.arxiv_2405_14648.aperyMembershipCheck`,
  `aperyMembershipCheck_iff_mem`: repaired Apéry-set membership test and correctness theorem on
  simplicial affine semigroups.

## Source correspondence

Section 5 (`\label{AperySection}`, lines 489–530) of `main.tex`
(`arXiv:2405.14648`).

## Formalization Notes

1. **Algorithm 4 (`\label{pertenencia_con_apery}`, line 508 — exclusion of `0` from
   `\mathcal{A}`)**: Line 508 initializes
   `\mathcal{A} \leftarrow \cap_{i \in [t]} \mathrm{Ap}(S, n_i) \setminus \{0\}`, which rejects
   non-zero integer combinations of ray multiplicities whose Apéry remainder is `0` (disproved in
   `Papers/arxiv_2405_14648/MembershipCounterexamples.lean`). Retaining `0` repairs this in
   `aperyMembershipCheck_iff_mem`.
2. **Algorithm 4 (`\label{pertenencia_con_apery}`, line 506 — omission of simpliciality from
   `\KwIn`)**: `\KwIn` requires only a `\mathcal{C}`-semigroup `S` rather than simpliciality
   (`IsLinearlyIndependentRays S`), failing when `t > p` (disproved in
   `Papers/arxiv_2405_14648/MembershipCounterexamples.lean`). Adding `IsLinearlyIndependentRays S`
   repairs this in `aperyMembershipCheck_iff_mem`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14648

open Function

/-! ### Characterization of `\bigcap_\tau \mathrm{Ap}(S, m_\tau)` and Ray-Apéry Decomposition -/

section AperyBoxDecomposition

variable {p : ℕ}

private lemma exists_finset_coeff_of_mem_closure_mem {F : Finset (Fin p → ℕ)} {y : Fin p → ℕ}
    (hy : y ∈ AddSubmonoid.closure (F : Set (Fin p → ℕ))) :
    ∃ c : F → ℕ, ∑ f : F, c f • f.1 = y := by
  classical
  induction hy using AddSubmonoid.closure_induction with
  | mem g hg => exact ⟨fun f ↦ if f = ⟨g, hg⟩ then 1 else 0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨ca, hca⟩ := iha; obtain ⟨cb, hcb⟩ := ihb
    exact ⟨ca + cb, by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hca, hcb]⟩

private lemma rayOrderBound_spec_mem {S : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S)
    (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0)
    (n : Fin p → ℕ) (hn : n ∈ S) :
    0 < rayOrderBound S m_ray n ∧
      rayOrderBound S m_ray n • n ∈ AddSubmonoid.closure (Set.range m_ray) := by
  have hcone_ray : coneOfSet (S : Set (Fin p → ℕ)) ≤ coneOfSet (Set.range m_ray) := by
    rw [coneOfSet_eq_coneOfSet_extremalRays hS]
    have hsub : (⋃ τ : ExtremalRay S, extremalRaySet τ) ⊆
        (coneOfSet (Set.range m_ray) : Set (Fin p → ℕ)) := by
      rintro _ ⟨_, ⟨τ, rfl⟩, hxτ⟩
      obtain ⟨e, heτ, _, he_span⟩ := exists_primitive_generator_extremalRay hS τ
      obtain ⟨k, hk_eq⟩ := he_span (m_ray τ) (hm τ).1.1
      have hkpos : 0 < k := by
        by_contra h0; rw [Nat.not_lt, Nat.le_zero] at h0; subst h0
        exact (hm τ).2 (by simpa using hk_eq)
      obtain ⟨m, rfl⟩ := he_span _ hxτ
      exact (coneOfSet _).nsmul_mem
        ((nsmul_mem_coneOfSet_iff _ hkpos e).mp (hk_eq ▸ subset_coneOfSet _ ⟨τ, rfl⟩)) m
    have hmono := coneOfSet_mono hsub; rwa [coneOfSet_coneOfSet] at hmono
  have hne : {q : ℕ | 0 < q ∧ q • n ∈ AddSubmonoid.closure (Set.range m_ray)}.Nonempty :=
    (mem_coneOfSet_iff_exists_nsmul_mem_closure (Set.range m_ray) n).mp
      (hcone_ray (closure_le_coneOfSet _ (AddSubmonoid.subset_closure hn)))
  exact Nat.sInf_mem hne

private lemma exists_ray_add_of_mem_closure_range_ne_zero {S : AddSubmonoid (Fin p → ℕ)}
    (m_ray : ExtremalRay S → (Fin p → ℕ)) {z : Fin p → ℕ}
    (hz : z ∈ AddSubmonoid.closure (Set.range m_ray)) (hz0 : z ≠ 0) :
    ∃ (τ : ExtremalRay S) (w : Fin p → ℕ),
      w ∈ AddSubmonoid.closure (Set.range m_ray) ∧ w + m_ray τ = z := by
  induction hz using AddSubmonoid.closure_induction with
  | mem g hg => obtain ⟨τ, rfl⟩ := hg; exact ⟨τ, 0, (AddSubmonoid.closure _).zero_mem, zero_add _⟩
  | zero => exact (hz0 rfl).elim
  | add a b ha hb iha ihb =>
    by_cases ha0 : a = 0
    · subst ha0; simpa using ihb (by simpa using hz0)
    · obtain ⟨τ, w, hw, hwa⟩ := iha ha0
      exact ⟨τ, w + b, (AddSubmonoid.closure _).add_mem hw hb, by rw [← hwa]; abel⟩

/-- **Lemma 22**: for a non-trivial affine semigroup `S` and ray elements
`m_ray τ ∈ (τ ∩ S) \ {0}`, the intersection `\bigcap_\tau \mathrm{Ap}(S, m_\tau)` equals
`\{s \in \Gamma \mid s - m_\tau \notin S,\ \forall \tau\}`. -/
theorem iInter_aperySet_eq_filter_gammaBoxSet {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hS_ne : S ≠ ⊥)
    (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm_ray : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0) :
    (⋂ τ : ExtremalRay S, aperySet S (m_ray τ)) =
      {s ∈ (let _ : S.FG := hS; gammaBoxSet S m_ray) |
        ∀ τ : ExtremalRay S, ¬ ∃ u ∈ (S : Set (Fin p → ℕ)), u + m_ray τ = s} := by
  let _ : S.FG := hS
  obtain ⟨τ₀⟩ := nonempty_extremalRay_of_ne_bot hS hS_ne
  ext s; simp only [Set.mem_iInter, mem_aperySet_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hs ↦ ?_, fun ⟨⟨c, _, hs_eq⟩, hnot⟩ τ ↦
    ⟨hs_eq ▸ AddSubmonoid.sum_mem S fun n _ ↦ S.nsmul_mem (msg_subset S n.2) _, hnot τ⟩⟩
  refine ⟨?_, fun τ ↦ (hs τ).2⟩
  obtain ⟨c, hcs⟩ := exists_finset_coeff_of_mem_closure_mem ((closure_msg_eq S).symm ▸ (hs τ₀).1)
  refine ⟨c, fun n ↦ ?_, hcs⟩
  by_contra hge; push Not at hge
  set q := rayOrderBound S m_ray n.1
  have hq_spec := rayOrderBound_spec_mem hS m_ray hm_ray n.1 (msg_subset S n.2)
  have hqn_ne0 : q • n.1 ≠ 0 := fun h0 ↦ zero_notMem_msg S
    ((nsmul_right_injective hq_spec.1.ne' (by simpa using h0) : n.1 = 0) ▸ n.2)
  obtain ⟨τ, w, hw_cl, hw_eq⟩ := exists_ray_add_of_mem_closure_range_ne_zero m_ray hq_spec.2 hqn_ne0
  have hwS : w ∈ S :=
    (AddSubmonoid.closure_le.mpr (Set.range_subset_iff.mpr fun τ' ↦ (hm_ray τ').1.2)) hw_cl
  refine (hs τ).2 ⟨w + ((c n - q) • n.1 + ∑ m ∈ Finset.univ.erase n, c m • m.1),
    S.add_mem hwS (S.add_mem (S.nsmul_mem (msg_subset S n.2) _)
      (AddSubmonoid.sum_mem S fun m _ ↦ S.nsmul_mem (msg_subset S m.2) _)), ?_⟩
  calc w + ((c n - q) • n.1 + ∑ m ∈ Finset.univ.erase n, c m • m.1) + m_ray τ
      _ = (w + m_ray τ) + ((c n - q) • n.1 + ∑ m ∈ Finset.univ.erase n, c m • m.1) := by abel
      _ = (q + (c n - q)) • n.1 + ∑ m ∈ Finset.univ.erase n, c m • m.1 := by
          rw [hw_eq, add_nsmul, add_assoc]
      _ = c n • n.1 + ∑ m ∈ Finset.univ.erase n, c m • m.1 := by rw [Nat.add_sub_of_le hge]
      _ = s := by
          rw [Finset.add_sum_erase Finset.univ (fun m : msg S ↦ c m • m.1) (Finset.mem_univ n)]
          exact hcs

/-- **Ray-Apéry decomposition**: every element `x ∈ S` of a non-trivial affine semigroup `S`
decomposes as `(\sum_\tau \lambda_\tau m_\tau) + a` with `\lambda_\tau \in \mathbb{N}` and
`a \in \bigcap_\tau \mathrm{Ap}(S, m_\tau)`. -/
theorem mem_iff_exists_rayCombo_add_aperySet {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hS_ne : S ≠ ⊥)
    (m_ray : ExtremalRay S → (Fin p → ℕ))
    (hm_ray : ∀ τ : ExtremalRay S, m_ray τ ∈ extremalRaySet τ ∩ S ∧ m_ray τ ≠ 0)
    (x : Fin p → ℕ) :
    let _ : Fintype (ExtremalRay S) := @Fintype.ofFinite _ (finite_extremalRay hS)
    x ∈ S ↔
      ∃ (coeff : ExtremalRay S → ℕ) (a : Fin p → ℕ),
        a ∈ (⋂ τ : ExtremalRay S, aperySet S (m_ray τ)) ∧
          (∑ τ : ExtremalRay S, coeff τ • m_ray τ) + a = x := by
  let _ : Fintype (ExtremalRay S) := @Fintype.ofFinite _ (finite_extremalRay hS)
  have : Nonempty (ExtremalRay S) := nonempty_extremalRay_of_ne_bot hS hS_ne
  refine ⟨fun hxS ↦ ?_, fun ⟨coeff, a, ha, hsum⟩ ↦ ?_⟩
  · have hind : ∀ (N : ℕ) (y : Fin p → ℕ), ∑ j : Fin p, y j = N → y ∈ S →
        ∃ (coeff : ExtremalRay S → ℕ) (a : Fin p → ℕ),
          a ∈ (⋂ τ : ExtremalRay S, aperySet S (m_ray τ)) ∧
            (∑ τ : ExtremalRay S, coeff τ • m_ray τ) + a = y := by
      intro N; induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro y hyN hyS
        by_cases ha : y ∈ ⋂ τ : ExtremalRay S, aperySet S (m_ray τ); · exact ⟨0, y, ha, by simp⟩
        rw [Set.mem_iInter] at ha; push Not at ha; obtain ⟨τ₀, hnot_ap⟩ := ha
        rw [mem_aperySet_iff] at hnot_ap; push Not at hnot_ap; obtain ⟨u, huS, hux⟩ := hnot_ap hyS
        have hm_pos : 0 < ∑ j : Fin p, m_ray τ₀ j := by
          by_contra h0; rw [Nat.not_lt, Nat.le_zero, Finset.sum_eq_zero_iff] at h0
          exact (hm_ray τ₀).2 (funext fun j ↦ h0 j (Finset.mem_univ j))
        have huN : ∑ j : Fin p, u j < N := by
          rw [← hyN, ← hux]; simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
        obtain ⟨coeff', a, ha_mem, hsum⟩ := ih (∑ j : Fin p, u j) huN u rfl huS
        classical
        refine ⟨Function.update coeff' τ₀ (coeff' τ₀ + 1), a, ha_mem, ?_⟩
        have hupd : ∑ τ : ExtremalRay S, Function.update coeff' τ₀ (coeff' τ₀ + 1) τ • m_ray τ =
            (∑ τ : ExtremalRay S, coeff' τ • m_ray τ) + m_ray τ₀ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ₀),
            ← Finset.add_sum_erase Finset.univ (fun τ ↦ coeff' τ • m_ray τ) (Finset.mem_univ τ₀)]
          simp only [Function.update_self, add_nsmul, one_nsmul]
          rw [Finset.sum_congr rfl fun τ hτ ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ)]]; abel
        rw [hupd, ← hux, ← hsum]; abel
    exact hind (∑ j : Fin p, x j) x rfl hxS
  · obtain ⟨τ₀⟩ := ‹Nonempty (ExtremalRay S)›
    rw [← hsum]; exact S.add_mem (AddSubmonoid.sum_mem S fun τ _ ↦ S.nsmul_mem (hm_ray τ).1.2 _)
      (Set.mem_iInter.mp ha τ₀).1

end AperyBoxDecomposition

/-! ### Simplicial Linear Independence and Repaired Algorithm 4 -/

section SimplicialMembership

variable {p : ℕ}

/-- An affine semigroup `S ≤ (Fin p → ℕ)` has linearly independent extremal rays if the rational
vectors `toRatVec p (rayMultiplicity S τ)` indexed by `τ : ExtremalRay S` are `\mathbb{Q}`-linearly
independent. -/
noncomputable def IsLinearlyIndependentRays (S : AddSubmonoid (Fin p → ℕ)) : Prop :=
  LinearIndependent ℚ (fun τ : ExtremalRay S ↦ toRatVec p (rayMultiplicity S τ))

/-- Definitional unfolding of `IsLinearlyIndependentRays`. -/
lemma isLinearlyIndependentRays_def (S : AddSubmonoid (Fin p → ℕ)) :
    IsLinearlyIndependentRays S ↔
      LinearIndependent ℚ (fun τ : ExtremalRay S ↦ toRatVec p (rayMultiplicity S τ)) :=
  Iff.rfl

/-- For a full-dimensional simplicial affine semigroup (`IsSimplicial S` and
`finrank \mathbb{Q} (span \mathbb{Q} (toRatVec p '' S)) = p`), the extremal ray multiplicities
are `\mathbb{Q}`-linearly independent. -/
theorem IsSimplicial.isLinearlyIndependentRays {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hsimp : IsSimplicial S)
    (hfull : Module.finrank ℚ (Submodule.span ℚ (toRatVec p '' (S : Set (Fin p → ℕ)))) = p) :
    IsLinearlyIndependentRays S := by
  let _ : Finite (ExtremalRay S) := finite_extremalRay hS
  let _ : Fintype (ExtremalRay S) := Fintype.ofFinite (ExtremalRay S)
  let v : ExtremalRay S → (Fin p → ℚ) := fun τ ↦ toRatVec p (rayMultiplicity S τ)
  let W : Submodule ℚ (Fin p → ℚ) := Submodule.span ℚ (Set.range v)
  have hleW : Submodule.span ℚ (toRatVec p '' (S : Set (Fin p → ℕ))) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨s, hsS, rfl⟩
    have hs_cone : s ∈ coneOfSet (⋃ τ : ExtremalRay S, extremalRaySet τ) := by
      rw [← coneOfSet_eq_coneOfSet_extremalRays hS]; exact subset_coneOfSet _ hsS
    rw [mem_coneOfSet_iff, coneHullOfSet_def, PointedCone.mem_hull_set] at hs_cone
    obtain ⟨c, hcsupp, _, hcsum⟩ := hs_cone; rw [← hcsum, Finsupp.sum]
    refine W.sum_mem fun w hw ↦ W.smul_mem _ ?_
    obtain ⟨y, hy, rfl⟩ := hcsupp hw; obtain ⟨_, ⟨τ, rfl⟩, hyτ⟩ := hy
    obtain ⟨e, heτ, _, he_span⟩ := exists_primitive_generator_extremalRay hS τ
    obtain ⟨k₀, hk₀_eq⟩ := he_span (rayMultiplicity S τ) (rayMultiplicity_mem_extremalRaySet hS τ)
    obtain ⟨k, rfl⟩ := he_span y hyτ
    have hk₀_pos : 0 < k₀ := by
      by_contra h0; rw [Nat.not_lt, Nat.le_zero] at h0; subst h0
      exact rayMultiplicity_ne_zero hS τ (by simpa using hk₀_eq)
    rw [show toRatVec p (k • e) = ((k : ℚ) / (k₀ : ℚ)) • v τ by
      dsimp only [v]; rw [hk₀_eq, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk₀_pos.ne')]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self τ))
  have hrankW : Module.finrank ℚ W = p :=
    le_antisymm (by simpa using Submodule.finrank_le W)
      (by simpa [hfull] using Submodule.finrank_mono hleW)
  refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
  change Fintype.card (ExtremalRay S) = Module.finrank ℚ W
  rw [hrankW, ← Nat.card_eq_fintype_card]; exact hsimp

/-- For `S ≤ (Fin p → ℕ)`, `x : Fin p → ℕ`, and an extremal ray `τ : ExtremalRay S`, the maximal
natural number `k` such that `x - k • rayMultiplicity S τ ∈ \mathcal{C}_S`
(i.e., `∃ c ∈ \mathcal{C}_S`, `k • rayMultiplicity S τ + c = x`), defaulting to `0` if unbounded. -/
noncomputable def greedyRayBound (S : AddSubmonoid (Fin p → ℕ)) (x : Fin p → ℕ)
    (τ : ExtremalRay S) : ℕ :=
  sSup {k : ℕ | ∃ c ∈ coneOfSet (S : Set (Fin p → ℕ)), k • rayMultiplicity S τ + c = x}

/-- Definitional unfolding of `greedyRayBound`. -/
lemma greedyRayBound_def (S : AddSubmonoid (Fin p → ℕ)) (x : Fin p → ℕ)
    (τ : ExtremalRay S) :
    greedyRayBound S x τ =
      sSup {k : ℕ | ∃ c ∈ coneOfSet (S : Set (Fin p → ℕ)), k • rayMultiplicity S τ + c = x} :=
  rfl

private lemma greedyRayBound_bddAbove {S : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S)
    (x : Fin p → ℕ) (τ : ExtremalRay S) :
    BddAbove {k : ℕ | ∃ c ∈ coneOfSet (S : Set (Fin p → ℕ)), k • rayMultiplicity S τ + c = x} := by
  refine ⟨∑ j : Fin p, x j, ?_⟩; rintro k ⟨c, _, rfl⟩
  have hm_pos : 1 ≤ ∑ j : Fin p, rayMultiplicity S τ j := by
    by_contra h0; rw [not_le, Nat.lt_one_iff, Finset.sum_eq_zero_iff] at h0
    exact rayMultiplicity_ne_zero hS τ (funext fun j ↦ h0 j (Finset.mem_univ j))
  calc k = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * ∑ j : Fin p, rayMultiplicity S τ j := Nat.mul_le_mul_left k hm_pos
    _ = ∑ j : Fin p, (k • rayMultiplicity S τ) j := by simp [Finset.mul_sum, Pi.smul_apply]
    _ ≤ ∑ j : Fin p, (k • rayMultiplicity S τ + c) j := Finset.sum_le_sum fun j _ ↦ by simp

/-- `greedyRayBound S x τ` attains the maximum `k` such that `x - k • mult_τ(S) ∈ 𝒞_S`. -/
theorem greedyRayBound_spec {S : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S)
    {x : Fin p → ℕ} (hx : x ∈ coneOfSet (S : Set (Fin p → ℕ))) (τ : ExtremalRay S) :
    (∃ c ∈ coneOfSet (S : Set (Fin p → ℕ)), greedyRayBound S x τ • rayMultiplicity S τ + c = x) ∧
      ∀ k : ℕ, (∃ c ∈ coneOfSet (S : Set (Fin p → ℕ)), k • rayMultiplicity S τ + c = x) →
        k ≤ greedyRayBound S x τ := by
  have hne : {k : ℕ | ∃ c ∈ coneOfSet (S : Set (Fin p → ℕ)),
      k • rayMultiplicity S τ + c = x}.Nonempty := ⟨0, x, hx, by simp⟩
  exact ⟨Nat.sSup_mem hne (greedyRayBound_bddAbove hS x τ),
    fun _ hk ↦ le_csSup (greedyRayBound_bddAbove hS x τ) hk⟩

private lemma exists_nonneg_rat_ray_repr {S : AddSubmonoid (Fin p → ℕ)} (hS : IsAffineSemigroup S)
    {t : ℕ} (e : Fin t ≃ ExtremalRay S) {z : Fin p → ℕ}
    (hz : z ∈ coneOfSet (S : Set (Fin p → ℕ))) :
    ∃ α : Fin t → ℚ, (∀ i : Fin t, 0 ≤ α i) ∧
      toRatVec p z = ∑ i : Fin t, α i • toRatVec p (rayMultiplicity S (e i)) := by
  have hz' : z ∈ coneOfSet (⋃ τ : ExtremalRay S, extremalRaySet τ) := by
    rwa [← coneOfSet_eq_coneOfSet_extremalRays hS]
  rw [mem_coneOfSet_iff, coneHullOfSet_def, PointedCone.mem_hull_set] at hz'
  obtain ⟨c, hcsupp, hc0, hcsum⟩ := hz'
  have hex : ∀ v : c.support, ∃ (i : Fin t) (r : ℚ),
      0 ≤ r ∧ v.1 = r • toRatVec p (rayMultiplicity S (e i)) := by
    intro v; obtain ⟨y, hy, hy_eq⟩ := hcsupp v.2; obtain ⟨_, ⟨τ, rfl⟩, hyτ⟩ := hy
    obtain ⟨g, hgτ, _, hg_span⟩ := exists_primitive_generator_extremalRay hS τ
    obtain ⟨k₀, hk₀_eq⟩ := hg_span (rayMultiplicity S τ) (rayMultiplicity_mem_extremalRaySet hS τ)
    obtain ⟨k, rfl⟩ := hg_span y hyτ
    have hk₀_pos : 0 < k₀ := by
      by_contra h0; rw [Nat.not_lt, Nat.le_zero] at h0; subst h0
      exact rayMultiplicity_ne_zero hS τ (by simpa using hk₀_eq)
    refine ⟨e.symm τ, (k : ℚ) / (k₀ : ℚ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [← hy_eq, e.apply_symm_apply, hk₀_eq, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk₀_pos.ne')]
  choose idx r hr0 hvr using hex
  refine ⟨fun i ↦ ∑ v : c.support, if idx v = i then c v.1 * r v else 0,
    fun i ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs
      · exact mul_nonneg (hc0 v.1) (hr0 v)
      · exact le_rfl, ?_⟩
  rw [← hcsum, Finsupp.sum, ← Finset.sum_attach]
  calc ∑ v : c.support, c v.1 • v.1
        = ∑ v : c.support, (c v.1 * r v) • toRatVec p (rayMultiplicity S (e (idx v))) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hvr v, smul_smul]
    _ = ∑ v : c.support, ∑ i : Fin t,
          (if idx v = i then c v.1 * r v else 0) • toRatVec p (rayMultiplicity S (e i)) :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_eq_single (idx v)
              (f := fun i : Fin t ↦
                (if idx v = i then c v.1 * r v else 0) • toRatVec p (rayMultiplicity S (e i)))
              (fun i _ hi ↦ by simp [hi.symm]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
            simp
    _ = ∑ i : Fin t, (∑ v : c.support, if idx v = i then c v.1 * r v else 0) •
          toRatVec p (rayMultiplicity S (e i)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_smul]

private lemma greedyRayBound_eq_of_residual {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hlin : IsLinearlyIndependentRays S)
    {t : ℕ} (e : Fin t ≃ ExtremalRay S) {x y : Fin p → ℕ}
    (hy : y ∈ coneOfSet (S : Set (Fin p → ℕ)))
    (w : Fin t → ℕ) (hwx : (∑ i : Fin t, w i • rayMultiplicity S (e i)) + y = x)
    {j : Fin t} (hwj : w j = 0) :
    greedyRayBound S y (e j) = greedyRayBound S x (e j) := by
  have hx : x ∈ coneOfSet (S : Set (Fin p → ℕ)) := hwx ▸ (coneOfSet _).add_mem
    (AddSubmonoid.sum_mem _ fun i _ ↦ (coneOfSet _).nsmul_mem
      (closure_le_coneOfSet _ (AddSubmonoid.subset_closure (rayMultiplicity_mem hS (e i)))) _) hy
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨c, hc, hcy⟩, _⟩ := greedyRayBound_spec hS hy (e j)
    refine (greedyRayBound_spec hS hx (e j)).2 _
      ⟨(∑ i : Fin t, w i • rayMultiplicity S (e i)) + c, ?_, by
        calc greedyRayBound S y (e j) • rayMultiplicity S (e j) +
                ((∑ i : Fin t, w i • rayMultiplicity S (e i)) + c)
              = (∑ i : Fin t, w i • rayMultiplicity S (e i)) +
                  (greedyRayBound S y (e j) • rayMultiplicity S (e j) + c) := by abel
            _ = (∑ i : Fin t, w i • rayMultiplicity S (e i)) + y := by rw [hcy]
            _ = x := hwx⟩
    exact (coneOfSet _).add_mem (AddSubmonoid.sum_mem _ fun i _ ↦ (coneOfSet _).nsmul_mem
      (closure_le_coneOfSet _ (AddSubmonoid.subset_closure (rayMultiplicity_mem hS (e i)))) _) hc
  · obtain ⟨⟨c, hc, hcx⟩, _⟩ := greedyRayBound_spec hS hx (e j)
    set k := greedyRayBound S x (e j)
    obtain ⟨αy, hαy0, hrepr_y⟩ := exists_nonneg_rat_ray_repr hS e hy
    obtain ⟨αc, hαc0, hrepr_c⟩ := exists_nonneg_rat_ray_repr hS e hc
    have hrat_eq :
        ∑ i : Fin t, (((w i : ℚ) + αy i) - ((if i = j then (k : ℚ) else 0) + αc i)) •
          toRatVec p (rayMultiplicity S (e i)) = 0 := by
      have h1 : toRatVec p x =
          ∑ i : Fin t, ((w i : ℚ) + αy i) • toRatVec p (rayMultiplicity S (e i)) := by
        rw [← hwx, map_add, map_sum, hrepr_y, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, add_smul]
      have h2 : toRatVec p x =
          ∑ i : Fin t, ((if i = j then (k : ℚ) else 0) + αc i) •
            toRatVec p (rayMultiplicity S (e i)) := by
        have hk_sum : (k : ℚ) • toRatVec p (rayMultiplicity S (e j)) =
            ∑ i : Fin t, (if i = j then (k : ℚ) else 0) • toRatVec p (rayMultiplicity S (e i)) := by
          rw [Finset.sum_eq_single j
            (f := fun i : Fin t ↦
              (if i = j then (k : ℚ) else 0) • toRatVec p (rayMultiplicity S (e i)))
            (fun _ _ hi ↦ by simp [hi]) (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
          simp
        rw [← hcx, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, hrepr_c, hk_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [add_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
    have hcoeff_eq := Fintype.linearIndependent_iff.mp (hlin.comp e e.injective) _ hrat_eq
    have hj_rel : αy j = (k : ℚ) + αc j := by have h := hcoeff_eq j; simp [hwj] at h; linarith
    have hdiff : toRatVec p y - toRatVec p (k • rayMultiplicity S (e j)) =
        αc j • toRatVec p (rayMultiplicity S (e j)) +
          ∑ i ∈ Finset.univ.erase j, αy i • toRatVec p (rayMultiplicity S (e i)) := by
      rw [hrepr_y, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hj_rel, add_smul]; abel
    have hle_y : k • rayMultiplicity S (e j) ≤ y := by
      intro coord
      have hnonneg : 0 ≤ (toRatVec p y - toRatVec p (k • rayMultiplicity S (e j))) coord := by
        rw [hdiff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        refine add_nonneg (mul_nonneg (hαc0 j) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
        simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (hαy0 i) (Nat.cast_nonneg _)
      simp only [Pi.sub_apply, toRatVec_apply] at hnonneg
      exact_mod_cast (show ((k • rayMultiplicity S (e j)) coord : ℚ) ≤ (y coord : ℚ) by linarith)
    let c' : Fin p → ℕ := y - k • rayMultiplicity S (e j)
    have hc'_add : k • rayMultiplicity S (e j) + c' = y :=
      funext fun coord ↦ Nat.add_sub_of_le (hle_y coord)
    have hc'_cone : c' ∈ coneOfSet (S : Set (Fin p → ℕ)) := by
      rw [mem_coneOfSet_iff, coneHullOfSet_def,
        show toRatVec p c' = toRatVec p y - toRatVec p (k • rayMultiplicity S (e j)) from
          eq_sub_of_add_eq' (by rw [← map_add, hc'_add]), hdiff]
      exact (PointedCone.hull _ _).add_mem (PointedCone.smul_mem _ (hαc0 j)
        (PointedCone.subset_hull ⟨rayMultiplicity S (e j), rayMultiplicity_mem hS (e j), rfl⟩))
        ((PointedCone.hull _ _).sum_mem fun i _ ↦ PointedCone.smul_mem _ (hαy0 i)
          (PointedCone.subset_hull ⟨rayMultiplicity S (e i), rayMultiplicity_mem hS (e i), rfl⟩))
    exact (greedyRayBound_spec hS hy (e j)).2 k ⟨c', hc'_cone, hc'_add⟩

/-- Auxiliary state `(y_k, v_k)` after executing the first `k` iterations of Algorithm 4's
sequential greedy reduction along an enumeration `e : Fin t ≃ ExtremalRay S`. -/
noncomputable def sequentialGreedyAux {t : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (e : Fin t ≃ ExtremalRay S) (x : Fin p → ℕ) :
    ℕ → (Fin p → ℕ) × (Fin t → ℕ)
  | 0 => (x, 0)
  | k + 1 =>
    let st := sequentialGreedyAux S e x k
    if hk : k < t then
      let idx : Fin t := ⟨k, hk⟩
      let bound := greedyRayBound S st.1 (e idx)
      (st.1 - bound • rayMultiplicity S (e idx), Function.update st.2 idx bound)
    else st

/-- Definitional unfolding of `sequentialGreedyAux` at `0`. -/
lemma sequentialGreedyAux_zero {t : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (e : Fin t ≃ ExtremalRay S) (x : Fin p → ℕ) :
    sequentialGreedyAux S e x 0 = (x, 0) :=
  rfl

/-- Definitional unfolding of `sequentialGreedyAux` at `k + 1`. -/
lemma sequentialGreedyAux_succ {t : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (e : Fin t ≃ ExtremalRay S) (x : Fin p → ℕ) (k : ℕ) :
    sequentialGreedyAux S e x (k + 1) =
      let st := sequentialGreedyAux S e x k
      if hk : k < t then
        let idx : Fin t := ⟨k, hk⟩
        let bound := greedyRayBound S st.1 (e idx)
        (st.1 - bound • rayMultiplicity S (e idx), Function.update st.2 idx bound)
      else st :=
  rfl

/-- The greedy ray-reduction upper bound vector `v = (v_0, \dots, v_{t-1})` computed sequentially
by Algorithm 4 along an enumeration `e : Fin t ≃ ExtremalRay S`. -/
noncomputable def sequentialGreedyBound {t : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (e : Fin t ≃ ExtremalRay S) (x : Fin p → ℕ) : Fin t → ℕ :=
  (sequentialGreedyAux S e x t).2

/-- Definitional unfolding of `sequentialGreedyBound`. -/
lemma sequentialGreedyBound_def {t : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (e : Fin t ≃ ExtremalRay S) (x : Fin p → ℕ) :
    sequentialGreedyBound S e x = (sequentialGreedyAux S e x t).2 :=
  rfl

private lemma sequentialGreedyAux_invariants {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) {t : ℕ} (e : Fin t ≃ ExtremalRay S)
    {x : Fin p → ℕ} (hx : x ∈ coneOfSet (S : Set (Fin p → ℕ))) :
    ∀ k ≤ t,
      (sequentialGreedyAux S e x k).1 ∈ coneOfSet (S : Set (Fin p → ℕ)) ∧
      (∀ j : Fin t, k ≤ j.1 → (sequentialGreedyAux S e x k).2 j = 0) ∧
      (∑ i : Fin t, (sequentialGreedyAux S e x k).2 i • rayMultiplicity S (e i)) +
        (sequentialGreedyAux S e x k).1 = x := by
  intro k; induction k with
  | zero => intro _; exact ⟨hx, fun _ _ ↦ rfl, by simp [sequentialGreedyAux_zero]⟩
  | succ k ih =>
    intro hkt; obtain ⟨hy_cone, hv_zero, hsum⟩ := ih (Nat.le_of_succ_le hkt)
    have hk : k < t := hkt
    rw [sequentialGreedyAux_succ]; simp only [hk, dite_true]
    set st := sequentialGreedyAux S e x k
    generalize hidx : (⟨k, hk⟩ : Fin t) = idx
    set bound := greedyRayBound S st.1 (e idx)
    obtain ⟨⟨c, hc, hcy⟩, _⟩ := greedyRayBound_spec hS hy_cone (e idx)
    have hsub_eq : st.1 - bound • rayMultiplicity S (e idx) = c := by
      ext coord
      have hcoord : (bound • rayMultiplicity S (e idx)) coord + c coord = st.1 coord :=
        congrFun hcy coord
      exact Nat.sub_eq_of_eq_add (by omega)
    refine ⟨hsub_eq ▸ hc, fun j hj ↦ ?_, ?_⟩
    · rw [Function.update_of_ne (fun h ↦ by
        have : j.1 = k := (congrArg Fin.val h).trans (congrArg Fin.val hidx.symm); omega)]
      exact hv_zero j (Nat.le_of_succ_le hj)
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ st.2 i • rayMultiplicity S (e i))
        (Finset.mem_univ idx)] at hsum
      simp only [Function.update_self]
      rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
      have hidx0 : st.2 idx = 0 := hv_zero idx (by simp [← hidx])
      rw [hidx0, zero_smul, zero_add] at hsum; rw [hsub_eq]
      calc
        bound • rayMultiplicity S (e idx) +
            (∑ i ∈ Finset.univ.erase idx, st.2 i • rayMultiplicity S (e i)) + c
            = (∑ i ∈ Finset.univ.erase idx, st.2 i • rayMultiplicity S (e i)) +
                (bound • rayMultiplicity S (e idx) + c) := by abel
        _ = (∑ i ∈ Finset.univ.erase idx, st.2 i • rayMultiplicity S (e i)) + st.1 := by rw [hcy]
        _ = x := hsum

/-- When `IsLinearlyIndependentRays S` holds, the sequential greedy ray-reduction vector
`sequentialGreedyBound S e x` coincides componentwise with `greedyRayBound S x (e i)`. -/
theorem sequentialGreedyBound_eq_greedyRayBound {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hlin : IsLinearlyIndependentRays S)
    {x : Fin p → ℕ} (hx : x ∈ coneOfSet (S : Set (Fin p → ℕ)))
    {t : ℕ} (e : Fin t ≃ ExtremalRay S) (i : Fin t) :
    sequentialGreedyBound S e x i = greedyRayBound S x (e i) := by
  have hstep : ∀ k ≤ t, ∀ j : Fin t, j.1 < k →
      (sequentialGreedyAux S e x k).2 j = greedyRayBound S x (e j) := by
    intro k; induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hkt j hj; have hk : k < t := hkt
      obtain ⟨hy_cone, hv_zero, hsum⟩ :=
        sequentialGreedyAux_invariants hS e hx k (Nat.le_of_succ_le hkt)
      rw [sequentialGreedyAux_succ]; simp only [hk, dite_true]
      generalize hidx : (⟨k, hk⟩ : Fin t) = idx
      by_cases hji : j = idx
      · subst hji; rw [Function.update_self]
        exact greedyRayBound_eq_of_residual hS hlin e hy_cone _ hsum
          (hv_zero j (by simp [← hidx]))
      · rw [Function.update_of_ne hji]
        exact ih (Nat.le_of_succ_le hkt) j
          (by have : j.1 ≠ k := fun h ↦ hji (Fin.ext (h.trans (congrArg Fin.val hidx))); omega)
  exact hstep t le_rfl i i.2

/-- Repaired Apéry membership check (Algorithm 4): checks whether
for an enumeration `e : Fin (Nat.card (ExtremalRay S)) ≃ ExtremalRay S` of the extremal rays of
`\mathcal{C}_S`, there exist coefficients `coeff` in the greedy box
`∀ i, coeff i ≤ sequentialGreedyBound S e x i` and an element
`a \in \bigcap_\tau \mathrm{Ap}(S, \mathrm{mult}_\tau(S))` (retaining `0`) such that
`(\sum_i coeff i • \mathrm{mult}_{e(i)}(S)) + a = x`. -/
noncomputable def aperyMembershipCheck (S : AddSubmonoid (Fin p → ℕ)) (x : Fin p → ℕ) : Prop :=
  ∃ (e : Fin (Nat.card (ExtremalRay S)) ≃ ExtremalRay S)
    (coeff : Fin (Nat.card (ExtremalRay S)) → ℕ) (a : Fin p → ℕ),
    (∀ i, coeff i ≤ sequentialGreedyBound S e x i) ∧
      a ∈ (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) ∧
      (∑ i, coeff i • rayMultiplicity S (e i)) + a = x

/-- Definitional unfolding of `aperyMembershipCheck`. -/
lemma aperyMembershipCheck_def (S : AddSubmonoid (Fin p → ℕ)) (x : Fin p → ℕ) :
    aperyMembershipCheck S x ↔
      ∃ (e : Fin (Nat.card (ExtremalRay S)) ≃ ExtremalRay S)
        (coeff : Fin (Nat.card (ExtremalRay S)) → ℕ) (a : Fin p → ℕ),
        (∀ i, coeff i ≤ sequentialGreedyBound S e x i) ∧
          a ∈ (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) ∧
          (∑ i, coeff i • rayMultiplicity S (e i)) + a = x :=
  Iff.rfl

/-- **Correctness of repaired Algorithm 4**: for an affine
semigroup `S` with linearly independent extremal rays (`IsLinearlyIndependentRays S`, in
particular any full-dimensional simplicial affine semigroup) and any `x \in \mathcal{C}_S`,
`aperyMembershipCheck S x` holds if and only if `x \in S`. -/
theorem aperyMembershipCheck_iff_mem {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) (hlin : IsLinearlyIndependentRays S)
    {x : Fin p → ℕ} (hx : x ∈ coneOfSet (S : Set (Fin p → ℕ))) :
    aperyMembershipCheck S x ↔ x ∈ S := by
  let _ : Finite (ExtremalRay S) := finite_extremalRay hS
  let _ : Fintype (ExtremalRay S) := Fintype.ofFinite (ExtremalRay S)
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨e, coeff, a, _, ha, hsum⟩
    by_cases hS_bot : S = ⊥
    · subst hS_bot
      have hx0 : x ∈ (⊥ : AddSubmonoid (Fin p → ℕ)) := by
        have hcone0 : coneOfSet ((⊥ : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ)) = ⊥ := by
          refine le_antisymm ?_ bot_le
          intro z hz; rw [mem_coneOfSet_iff, coneHullOfSet_def] at hz
          rw [show toRatVec p '' ((⊥ : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ)) = {0} by
            ext v; simp] at hz
          change toRatVec p z ∈ Submodule.span {q : ℚ // 0 ≤ q} ({0} : Set (Fin p → ℚ)) at hz
          rw [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hz
          exact AddSubmonoid.mem_bot.mpr (toRatVec_injective p (hz.trans (map_zero _).symm))
        rwa [hcone0] at hx
      rw [AddSubmonoid.mem_bot.mp hx0]; exact (⊥ : AddSubmonoid (Fin p → ℕ)).zero_mem
    · obtain ⟨τ₀⟩ := nonempty_extremalRay_of_ne_bot hS hS_bot
      rw [← hsum]; exact S.add_mem
        (AddSubmonoid.sum_mem S fun i _ ↦ S.nsmul_mem (rayMultiplicity_mem hS (e i)) _)
        (Set.mem_iInter.mp ha τ₀).1
  · intro hxS
    by_cases hS_bot : S = ⊥
    · subst hS_bot; rw [AddSubmonoid.mem_bot.mp hxS]
      have hemp : IsEmpty (ExtremalRay (⊥ : AddSubmonoid (Fin p → ℕ))) :=
        ⟨fun τ ↦ let ⟨_, _, hyS, hy0⟩ := exists_mem_extremalRaySet_inter_ne_zero τ
          hy0 (AddSubmonoid.mem_bot.mp hyS)⟩
      have hemp_fin : IsEmpty (Fin (Nat.card (ExtremalRay (⊥ : AddSubmonoid (Fin p → ℕ))))) := by
        rw [Nat.card_eq_zero.mpr (Or.inl hemp)]; exact Fin.isEmpty
      exact ⟨Equiv.equivOfIsEmpty _ _, 0, 0, fun i ↦ (hemp_fin.false i).elim,
        Set.mem_iInter.mpr fun τ ↦ (hemp.false τ).elim, by simp⟩
    · obtain ⟨coeff', a, ha, hsum⟩ :=
        (mem_iff_exists_rayCombo_add_aperySet hS hS_bot (rayMultiplicity S)
          (fun τ ↦ ⟨⟨rayMultiplicity_mem_extremalRaySet hS τ, rayMultiplicity_mem hS τ⟩,
            rayMultiplicity_ne_zero hS τ⟩) x).mp hxS
      let e : Fin (Nat.card (ExtremalRay S)) ≃ ExtremalRay S := (Finite.equivFinOfCardEq rfl).symm
      refine ⟨e, fun i ↦ coeff' (e i), a, fun i ↦ ?_, ha, ?_⟩
      · rw [sequentialGreedyBound_eq_greedyRayBound hS hlin hx e i]
        refine (greedyRayBound_spec hS hx (e i)).2 (coeff' (e i))
          ⟨(∑ τ ∈ Finset.univ.erase (e i), coeff' τ • rayMultiplicity S τ) + a, ?_, ?_⟩
        · exact (coneOfSet _).add_mem (AddSubmonoid.sum_mem _ fun τ _ ↦ (coneOfSet _).nsmul_mem
              (closure_le_coneOfSet _ (AddSubmonoid.subset_closure (rayMultiplicity_mem hS τ))) _)
            (closure_le_coneOfSet _ (AddSubmonoid.subset_closure (Set.mem_iInter.mp ha (e i)).1))
        · calc coeff' (e i) • rayMultiplicity S (e i) +
                ((∑ τ ∈ Finset.univ.erase (e i), coeff' τ • rayMultiplicity S τ) + a)
              _ = (coeff' (e i) • rayMultiplicity S (e i) +
                    ∑ τ ∈ Finset.univ.erase (e i), coeff' τ • rayMultiplicity S τ) + a := by abel
              _ = (∑ τ : ExtremalRay S, coeff' τ • rayMultiplicity S τ) + a := by
                  rw [Finset.add_sum_erase Finset.univ
                    (fun τ : ExtremalRay S ↦ coeff' τ • rayMultiplicity S τ)
                    (Finset.mem_univ (e i))]
              _ = x := hsum
      · rw [Equiv.sum_comp e (fun τ ↦ coeff' τ • rayMultiplicity S τ)]; exact hsum

end SimplicialMembership


end Papers.arxiv_2405_14648
