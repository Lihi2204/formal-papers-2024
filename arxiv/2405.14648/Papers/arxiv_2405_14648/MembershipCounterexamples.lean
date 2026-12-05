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

public import Papers.arxiv_2405_14648.Membership

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Unconditioned Apéry-Set Membership Testing

Formalizes explicit counterexamples showing the necessity of both conditions in the repaired
membership algorithm (`aperyMembershipCheck_iff_mem`) for Section 5 (`\label{AperySection}`,
lines 489–530) of García-García, Tapia-Ramos, and Vigneron-Tenorio (`arXiv:2405.14648`).

## Main declarations

- `Papers.arxiv_2405_14648.nat1_fg`: finite generation of
  `\top \le (\mathrm{Fin}\ 1 \to \mathbb{N})`.
- `Papers.arxiv_2405_14648.algorithm4_zero_exclusion_counterexample`: counterexample on
  `S = \mathbb{N}` (`x = (1)`) showing that excluding `0` from `\mathcal{A}` causes Algorithm 4
  (`\label{pertenencia_con_apery}`, line 508) to reject elements of `S`.
- `Papers.arxiv_2405_14648.nonSimplicialExampleSemigroup`: 4-ray non-simplicial
  `\mathcal{C}`-semigroup in `\mathbb{N}^3`.
- `Papers.arxiv_2405_14648.algorithm4_nonSimplicial_counterexample`: counterexample on
  `nonSimplicialExampleSemigroup` (`x = (7, 8, 8)`) showing that omitting simpliciality from
  `\KwIn` (line 506) lets the sequential greedy box miss valid Apéry representations.

## Source correspondence

Section 5 (`\label{AperySection}`, lines 504–523) of `main.tex`
(`arXiv:2405.14648`).

## Formalization Notes

1. **Algorithm 4 (`\label{pertenencia_con_apery}`, line 508 — exclusion of `0` from
   `\mathcal{A}`)**: Line 508 initializes
   `\mathcal{A} \leftarrow \cap_{i \in [t]} \mathrm{Ap}(S, n_i) \setminus \{0\}`. When `x \in S`
   is a non-zero integer combination of ray multiplicities, its unique Apéry remainder is `0`, so
   excluding `0` causes Algorithm 4 to reject `x` (`algorithm4_zero_exclusion_counterexample`).
2. **Algorithm 4 (`\label{pertenencia_con_apery}`, line 506 — omission of simpliciality from
   `\KwIn`)**: Although the caption specifies a simplicial affine semigroup, `\KwIn` requires only
   a `\mathcal{C}`-semigroup `S` and `x \in \mathcal{C}_S`. When `t > p`, ray dependencies let the
   sequential greedy loop exhaust another ray's cone budget, producing a box
   `[0, v_1] \times \dots \times [0, v_t]` that misses the coefficients of `x \in S` even with
   `0 \in \mathcal{A}` (`algorithm4_nonSimplicial_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2405_14648

open Function

/-! ### Counterexamples to Unconditioned Algorithm 4 -/

section Counterexamples

private noncomputable def cyclicAddEquivNat {M : Type*} [AddCancelCommMonoid M] [HasUniqueDiv M]
    (g0 : M) (hgen : ∀ a : M, ∃ k : ℕ, a = k • g0) (htors : ∀ k : ℕ, k • g0 = 0 → k = 0) :
    ℕ ≃+ M where
  toFun k := k • g0
  invFun a := (hgen a).choose
  left_inv k := by
    dsimp only
    suffices ∀ a b : ℕ, a • g0 = b • g0 → a = b from
      this _ _ (hgen (k • g0)).choose_spec.symm
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · exact (this b a hab.symm (le_of_not_ge hle)).symm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle; rw [hd, add_nsmul] at hab
    have hd0 := htors d (add_left_cancel (by simpa using hab.symm : a • g0 + d • g0 = a • g0 + 0))
    omega
  right_inv a := (hgen a).choose_spec.symm
  map_add' a b := add_nsmul g0 a b

private lemma dim_eq_one_of_cyclic_torsionFree {M : Type*} [AddCancelCommMonoid M]
    [HasUniqueDiv M] (g0 : M) (hgen : ∀ a : M, ∃ k : ℕ, a = k • g0)
    (htors : ∀ k : ℕ, k • g0 = 0 → k = 0) : AffineAddMonoid.dim M = 1 :=
  (AffineAddMonoid.dim_congr (cyclicAddEquivNat g0 hgen htors).symm).trans AffineAddMonoid.dim_nat

/-- `⊤ ≤ (Fin 1 → ℕ)` is finitely generated as an additive submonoid. -/
lemma nat1_fg : (⊤ : AddSubmonoid (Fin 1 → ℕ)).FG :=
  AddSubmonoid.isAddFG_iff.mpr ⟨{![1]}, le_antisymm le_top fun x _ ↦ by
    rw [show x = x 0 • ![1] by ext i; fin_cases i; simp]
    exact (AddSubmonoid.closure _).nsmul_mem (AddSubmonoid.subset_closure (by simp)) _⟩

private lemma nat1_dim_top :
    AffineAddMonoid.dim (coneOfSet ((⊤ : AddSubmonoid (Fin 1 → ℕ)) : Set (Fin 1 → ℕ))) = 1 :=
  dim_eq_one_of_cyclic_torsionFree ⟨![1], subset_coneOfSet _ trivial⟩
    (fun a ↦ ⟨a.1 0, Subtype.ext (by ext i; fin_cases i; simp)⟩)
    (fun k hk ↦ by simpa using congrFun (congrArg Subtype.val hk) 0)

private lemma nat1_dim_sat_top :
    AffineAddMonoid.dim (⊤ : SaturatedAddSubmonoid
      (coneOfSet ((⊤ : AddSubmonoid (Fin 1 → ℕ)) : Set (Fin 1 → ℕ)))) = 1 :=
  (AffineAddMonoid.dim_congr (AddSubmonoid.topEquiv :
    (⊤ : SaturatedAddSubmonoid
      (coneOfSet ((⊤ : AddSubmonoid (Fin 1 → ℕ)) : Set (Fin 1 → ℕ)))).toAddSubmonoid ≃+
      coneOfSet ((⊤ : AddSubmonoid (Fin 1 → ℕ)) : Set (Fin 1 → ℕ)))).trans nat1_dim_top

private lemma nat1_extremalRay_unique (τ : ExtremalRay (⊤ : AddSubmonoid (Fin 1 → ℕ))) :
    τ = ⟨⊤, nat1_dim_sat_top⟩ := by
  have _ : AddMonoid.FG (coneOfSet ((⊤ : AddSubmonoid (Fin 1 → ℕ)) : Set (Fin 1 → ℕ))) :=
    (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (coneOfSet_fg_of_fg nat1_fg)
  have hdim := τ.2
  apply Subtype.ext; by_contra hne; have hlt := SaturatedAddSubmonoid.dim_lt_dim_of_ne_top hne
  rw [nat1_dim_top] at hlt; omega

private lemma nat1_rayMultiplicity_eq (τ : ExtremalRay (⊤ : AddSubmonoid (Fin 1 → ℕ))) :
    rayMultiplicity (⊤ : AddSubmonoid (Fin 1 → ℕ)) τ = ![1] := by
  have hm_ne := rayMultiplicity_ne_zero nat1_fg τ
  have hm_le := rayMultiplicity_le_of_mem nat1_fg τ
    (by rw [nat1_extremalRay_unique τ]; exact ⟨⟨![1], subset_coneOfSet _ trivial⟩, trivial, rfl⟩)
    trivial (by decide)
  ext i; fin_cases i; dsimp only
  change rayMultiplicity (⊤ : AddSubmonoid (Fin 1 → ℕ)) τ 0 = 1
  have hle1 : rayMultiplicity (⊤ : AddSubmonoid (Fin 1 → ℕ)) τ 0 ≤ 1 := hm_le 0
  have hne0 : rayMultiplicity (⊤ : AddSubmonoid (Fin 1 → ℕ)) τ 0 ≠ 0 :=
    fun h0 ↦ hm_ne (by ext j; fin_cases j; exact h0)
  omega

/-- **Counterexample 1 to Algorithm 4 (excluding `0` from `\mathcal{A}`)**:
On `S = \mathbb{N}` (`\top \le (\mathrm{Fin}\ 1 \to \mathbb{N})`), `S` is a simplicial
`\mathcal{C}`-semigroup with `\bigcap_\tau \mathrm{Ap}(S, \mathrm{mult}_\tau(S)) = \{0\}`.
Excluding `0` at line 508 of `main.tex` yields
`\mathcal{A} = \emptyset`, causing Algorithm 4 to reject `x = (1) \in S`, whereas
`aperyMembershipCheck S ![1]` holds. -/
theorem algorithm4_zero_exclusion_counterexample :
    let S : AddSubmonoid (Fin 1 → ℕ) := ⊤
    IsCSemigroup S ∧ IsSimplicial S ∧ IsLinearlyIndependentRays S ∧
      (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) = {0} ∧
      (![1] : Fin 1 → ℕ) ∈ S ∧
      (¬ ∃ (coeff : ExtremalRay S → ℕ) (a : Fin 1 → ℕ),
        a ∈ (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) \ {0} ∧
        (let _ : Fintype (ExtremalRay S) := @Fintype.ofFinite _ (finite_extremalRay nat1_fg)
         (∑ τ : ExtremalRay S, coeff τ • rayMultiplicity S τ) + a = ![1])) ∧
      aperyMembershipCheck S ![1] := by
  intro S; let _ : Finite (ExtremalRay S) := finite_extremalRay nat1_fg
  let _ : Fintype (ExtremalRay S) := Fintype.ofFinite (ExtremalRay S)
  let τ₀ : ExtremalRay S := ⟨⊤, nat1_dim_sat_top⟩
  have huniq : ∀ τ : ExtremalRay S, τ = τ₀ := nat1_extremalRay_unique
  have hcard1 : Nat.card (ExtremalRay S) = 1 := by
    have _ : Unique (ExtremalRay S) := ⟨⟨τ₀⟩, huniq⟩; exact Nat.card_unique
  have hlin : IsLinearlyIndependentRays S := by
    rw [isLinearlyIndependentRays_def, Fintype.linearIndependent_iff]; intro g hg τ
    rw [Finset.sum_eq_single τ₀] at hg
    · rw [nat1_rayMultiplicity_eq τ₀] at hg
      have h0 : g τ₀ = 0 := by simpa [toRatVec_apply] using congrFun hg 0
      rw [huniq τ]; exact h0
    · intro τ' _ hne; exact (hne (huniq τ')).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hiInter : (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) = {0} := by
    ext x; simp only [Set.mem_iInter, mem_aperySet_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_,
      fun h ↦ h ▸ fun τ ↦ zero_mem_aperySet S (rayMultiplicity_ne_zero nat1_fg τ)⟩
    obtain ⟨_, hnot⟩ := hx τ₀; rw [nat1_rayMultiplicity_eq τ₀] at hnot; by_contra hx0
    have hx_pos : 1 ≤ x 0 := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      hx0 (funext fun i ↦ by fin_cases i; exact h0)
    exact hnot ⟨![x 0 - 1], trivial, funext fun i ↦ by fin_cases i; simp; omega⟩
  refine ⟨⟨nat1_fg, by simp [S]⟩, hcard1, hlin, hiInter, trivial, ?_, ?_⟩
  · rw [hiInter, sdiff_self]; rintro ⟨_, _, ha, _⟩; exact ha
  · exact (aperyMembershipCheck_iff_mem nat1_fg hlin
      (subset_coneOfSet _ (trivial : (![1] : Fin 1 → ℕ) ∈ S))).mpr trivial

/-- The 4-ray non-simplicial `\mathcal{C}`-semigroup
`S \le (\mathrm{Fin}\ 3 \to \mathbb{N})` with extremal ray multiplicities `(3,0,3)`, `(0,2,2)`,
`(2,4,2)`, and `(2,1,1)` used in `algorithm4_nonSimplicial_counterexample`. -/
noncomputable def nonSimplicialExampleSemigroup : AddSubmonoid (Fin 3 → ℕ) :=
  AddSubmonoid.closure {![3, 0, 3], ![4, 0, 4], ![5, 0, 5], ![0, 2, 2], ![0, 3, 3], ![2, 4, 2],
    ![3, 6, 3], ![2, 1, 1], ![1, 1, 1], ![3, 3, 2], ![2, 2, 3], ![3, 1, 4], ![1, 2, 3],
    ![1, 4, 3], ![1, 5, 4], ![4, 9, 5], ![5, 11, 6], ![5, 1, 4], ![6, 1, 5], ![9, 4, 5],
    ![11, 5, 6]}

/-- Definitional unfolding of `nonSimplicialExampleSemigroup`. -/
lemma nonSimplicialExampleSemigroup_def :
    nonSimplicialExampleSemigroup =
      AddSubmonoid.closure {![3, 0, 3], ![4, 0, 4], ![5, 0, 5], ![0, 2, 2], ![0, 3, 3], ![2, 4, 2],
        ![3, 6, 3], ![2, 1, 1], ![1, 1, 1], ![3, 3, 2], ![2, 2, 3], ![3, 1, 4], ![1, 2, 3],
        ![1, 4, 3], ![1, 5, 4], ![4, 9, 5], ![5, 11, 6], ![5, 1, 4], ![6, 1, 5], ![9, 4, 5],
        ![11, 5, 6]} := rfl

private def inNonSimplicialPyramid (v : Fin 3 → ℕ) : Prop :=
  v 2 ≤ v 0 + v 1 ∧ v 1 ≤ v 2 + v 0 ∧ v 0 + v 1 ≤ 3 * v 2 ∧ v 0 ≤ v 2 + v 1

private lemma nonSimplicial_exists_generator_combo (u : Fin 3 → ℕ)
    (hpyr : inNonSimplicialPyramid u) :
    ∃ (a b c d e : ℕ), u = a • ![1, 0, 1] + b • ![0, 1, 1] + c • ![1, 2, 1] +
      d • ![2, 1, 1] + e • ![1, 1, 1] := by
  have hind : ∀ (w : ℕ) (v : Fin 3 → ℕ), v 2 = w → inNonSimplicialPyramid v →
      ∃ (a b c d e : ℕ), v = a • ![1, 0, 1] + b • ![0, 1, 1] + c • ![1, 2, 1] +
        d • ![2, 1, 1] + e • ![1, 1, 1] := by
    intro w; induction w with
    | zero => intro v hvz ⟨h1, _, _, _⟩
              refine ⟨0, 0, 0, 0, 0, funext fun i ↦ ?_⟩
              fin_cases i
              · simp at hvz ⊢; omega
              · simp at hvz ⊢; omega
              · simp [hvz]
    | succ w ihw =>
      intro v hvz ⟨h1, h2, h3, h4⟩
      by_cases hc1 : v 2 = v 0 + v 1
      · exact ⟨v 0, v 1, 0, 0, 0, by ext i; fin_cases i <;> simp; omega⟩
      by_cases hc2 : v 1 = v 2 + v 0
      · exact ⟨0, v 2 - v 0, v 0, 0, 0, by ext i; fin_cases i <;> simp <;> omega⟩
      by_cases hc3 : v 0 = v 2 + v 1
      · exact ⟨v 2 - v 1, 0, 0, v 1, 0, by ext i; fin_cases i <;> simp <;> omega⟩
      by_cases hc4 : v 0 + v 1 = 3 * v 2
      · exact ⟨0, 0, v 1 - v 2, v 0 - v 2, 0, by ext i; fin_cases i <;> simp <;> omega⟩
      let v' : Fin 3 → ℕ := ![v 0 - 1, v 1 - 1, v 2 - 1]
      obtain ⟨a, b, c, d, e, hv'_eq⟩ := ihw v' (by simp [v', hvz])
        ⟨by simp [v']; omega, by simp [v']; omega, by simp [v']; omega, by simp [v']; omega⟩
      refine ⟨a, b, c, d, e + 1, ?_⟩
      have hv_eq : v = v' + ![1, 1, 1] := by
        ext i; fin_cases i
        all_goals (simp [v']; omega)
      rw [hv_eq, hv'_eq, add_nsmul, one_nsmul]; abel
  exact hind (u 2) u rfl hpyr

private lemma nonSimplicial_mem_cone_iff (v : Fin 3 → ℕ) :
    v ∈ coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ)) ↔
      inNonSimplicialPyramid v := by
  let S := nonSimplicialExampleSemigroup; constructor
  · intro hv; rw [mem_coneOfSet_iff, coneHullOfSet_def] at hv
    have hinv : ∀ u ∈ PointedCone.hull ℚ (toRatVec 3 '' (S : Set (Fin 3 → ℕ))),
        u 2 ≤ u 0 + u 1 ∧ u 1 ≤ u 2 + u 0 ∧ u 0 + u 1 ≤ 3 * u 2 ∧ u 0 ≤ u 2 + u 1 := by
      intro u hu; induction hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨s, hsS, rfl⟩ := hw
        have hsN : inNonSimplicialPyramid s := by
          change s ∈ AddSubmonoid.closure _ at hsS
          induction hsS using AddSubmonoid.closure_induction with
          | mem g hg =>
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
            rcases hg with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [inNonSimplicialPyramid]
          | zero => simp [inNonSimplicialPyramid]
          | add a b _ _ iha ihb =>
            rcases iha with ⟨ha1, ha2, ha3, ha4⟩; rcases ihb with ⟨hb1, hb2, hb3, hb4⟩
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
        rcases hsN with ⟨h1, h2, h3, h4⟩; simp only [toRatVec_apply]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2,
          by exact_mod_cast h3, by exact_mod_cast h4⟩
      | zero => simp
      | add a b _ _ iha ihb =>
        rcases iha with ⟨ha1, ha2, ha3, ha4⟩; rcases ihb with ⟨hb1, hb2, hb3, hb4⟩
        refine ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
      | smul c a _ iha =>
        rcases c with ⟨q, hq⟩; rcases iha with ⟨ha1, ha2, ha3, ha4⟩
        change 0 ≤ q at hq; change q * a 2 ≤ q * a 0 + q * a 1 ∧ q * a 1 ≤ q * a 2 + q * a 0 ∧
          q * a 0 + q * a 1 ≤ 3 * (q * a 2) ∧ q * a 0 ≤ q * a 2 + q * a 1
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    obtain ⟨h1, h2, h3, h4⟩ := hinv _ hv; simp only [toRatVec_apply] at h1 h2 h3 h4
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  · intro hpyr
    have hray_cone : ∀ (m : ℕ) (w g : Fin 3 → ℕ), 0 < m → m • w = g → g ∈ S →
        w ∈ coneOfSet (S : Set (Fin 3 → ℕ)) := fun m w g hm hmv hg ↦
      (nsmul_mem_coneOfSet_iff _ hm _).mp (hmv ▸ subset_coneOfSet _ hg)
    have hr1 := hray_cone 3 ![1, 0, 1] ![3, 0, 3] (by omega) (by decide)
      (AddSubmonoid.subset_closure (by simp))
    have hr2 := hray_cone 2 ![0, 1, 1] ![0, 2, 2] (by omega) (by decide)
      (AddSubmonoid.subset_closure (by simp))
    have hr3 := hray_cone 2 ![1, 2, 1] ![2, 4, 2] (by omega) (by decide)
      (AddSubmonoid.subset_closure (by simp))
    obtain ⟨a, b, c, d, e, rfl⟩ := nonSimplicial_exists_generator_combo v hpyr
    exact (coneOfSet _).add_mem ((coneOfSet _).add_mem ((coneOfSet _).add_mem
      ((coneOfSet _).add_mem ((coneOfSet _).nsmul_mem hr1 a) ((coneOfSet _).nsmul_mem hr2 b))
      ((coneOfSet _).nsmul_mem hr3 c))
      ((coneOfSet _).nsmul_mem (subset_coneOfSet _ (AddSubmonoid.subset_closure (by simp))) d))
      ((coneOfSet _).nsmul_mem (subset_coneOfSet _ (AddSubmonoid.subset_closure (by simp))) e)

private lemma nonSimplicial_nsmul_base_mem {v g2 g3 g4 : Fin 3 → ℕ}
    (hg2 : 2 • v = g2) (hg3 : 3 • v = g3) (hg4 : 4 • v = g4)
    (hg2S : g2 ∈ nonSimplicialExampleSemigroup) (hg3S : g3 ∈ nonSimplicialExampleSemigroup)
    (hg4S : g4 ∈ nonSimplicialExampleSemigroup) {k : ℕ} (hk : 2 ≤ k) :
    k • v ∈ nonSimplicialExampleSemigroup := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  rcases eq_or_lt_of_le hk with rfl | hk3; · rwa [hg2]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with rfl | hk4; · rwa [hg3]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk4) with rfl | hk5; · rwa [hg4]
  exact (show k • v = (k - 2) • v + 2 • v by rw [← add_nsmul, Nat.sub_add_cancel (by omega)]) ▸
    nonSimplicialExampleSemigroup.add_mem (ih (k - 2) (by omega) (by omega))
      (ih 2 (by omega) le_rfl)

private def nonSimplicialGenList : List (Fin 3 → ℕ) :=
  [![3, 0, 3], ![4, 0, 4], ![5, 0, 5], ![0, 2, 2], ![0, 3, 3], ![2, 4, 2], ![3, 6, 3],
   ![2, 1, 1], ![1, 1, 1], ![3, 3, 2], ![2, 2, 3], ![3, 1, 4], ![1, 2, 3],
   ![1, 4, 3], ![1, 5, 4], ![4, 9, 5], ![5, 11, 6], ![5, 1, 4], ![6, 1, 5], ![9, 4, 5], ![11, 5, 6]]

private lemma nonSimplicial_mem_of_mem_genList {v : Fin 3 → ℕ} (hv : v ∈ nonSimplicialGenList) :
    v ∈ nonSimplicialExampleSemigroup :=
  AddSubmonoid.subset_closure (by simpa [nonSimplicialGenList] using hv)

private lemma nonSimplicial_h16_mem {u : Fin 3 → ℕ} (hu16 : 16 ≤ u 2)
    (hpyr : inNonSimplicialPyramid u) : u ∈ nonSimplicialExampleSemigroup := by
  let S := nonSimplicialExampleSemigroup
  have he111 : (![1, 1, 1] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
  have h4_011 := S.add_mem (nonSimplicial_mem_of_mem_genList (v := ![0, 2, 2]) (by decide))
    (nonSimplicial_mem_of_mem_genList (v := ![0, 2, 2]) (by decide))
  have h4_121 := S.add_mem (nonSimplicial_mem_of_mem_genList (v := ![2, 4, 2]) (by decide))
    (nonSimplicial_mem_of_mem_genList (v := ![2, 4, 2]) (by decide))
  have ha_mem : ∀ k : ℕ, k ≠ 1 → k ≠ 2 → k • (![1, 0, 1] : Fin 3 → ℕ) ∈ S := by
    intro k; induction k using Nat.strong_induction_on with | ind k ihk =>
    intro hk1 hk2; rcases Nat.eq_zero_or_pos k with rfl | _; · simp
    rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk4
    · exact (show (3 : ℕ) • (![1, 0, 1] : Fin 3 → ℕ) = ![3, 0, 3] by decide) ▸
        nonSimplicial_mem_of_mem_genList (by decide)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk4) with rfl | hk5
    · exact (show (4 : ℕ) • (![1, 0, 1] : Fin 3 → ℕ) = ![4, 0, 4] by decide) ▸
        nonSimplicial_mem_of_mem_genList (by decide)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk5) with rfl | hk6
    · exact (show (5 : ℕ) • (![1, 0, 1] : Fin 3 → ℕ) = ![5, 0, 5] by decide) ▸
        nonSimplicial_mem_of_mem_genList (by decide)
    exact (show k • (![1, 0, 1] : Fin 3 → ℕ) = (k - 3) • ![1, 0, 1] + 3 • ![1, 0, 1] by
      rw [← add_nsmul, Nat.sub_add_cancel (by omega)]) ▸
      S.add_mem (ihk (k - 3) (by omega) (by omega) (by omega))
        (ihk 3 (by omega) (by omega) (by omega))
  have hb_mem : ∀ k : ℕ, k ≠ 1 → k • (![0, 1, 1] : Fin 3 → ℕ) ∈ S := fun k _ ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | _; · simp
    exact nonSimplicial_nsmul_base_mem (v := ![0, 1, 1]) (by decide) (by decide) (by decide)
      (nonSimplicial_mem_of_mem_genList (v := ![0, 2, 2]) (by decide))
      (nonSimplicial_mem_of_mem_genList (v := ![0, 3, 3]) (by decide)) h4_011 (by omega)
  have hc_mem : ∀ k : ℕ, k ≠ 1 → k • (![1, 2, 1] : Fin 3 → ℕ) ∈ S := fun k _ ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | _; · simp
    exact nonSimplicial_nsmul_base_mem (v := ![1, 2, 1]) (by decide) (by decide) (by decide)
      (nonSimplicial_mem_of_mem_genList (v := ![2, 4, 2]) (by decide))
      (nonSimplicial_mem_of_mem_genList (v := ![3, 6, 3]) (by decide)) h4_121 (by omega)
  have hcd_all : ∀ c d : ℕ, 1 ≤ c → 1 ≤ d →
      c • (![1, 2, 1] : Fin 3 → ℕ) + d • ![2, 1, 1] ∈ S := by
    intro c d hc hd
    have h332 : (![3, 3, 2] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
    have h211 : (![2, 1, 1] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
    have hstep : (![1, 2, 1] : Fin 3 → ℕ) + ![3, 3, 2] ∈ S :=
      (show (![1, 2, 1] : Fin 3 → ℕ) + ![3, 3, 2] = ![2, 4, 2] + ![2, 1, 1] by decide) ▸
        S.add_mem (nonSimplicial_mem_of_mem_genList (by decide)) h211
    by_cases hcd : c ≤ d
    · have heq : c • (![1, 2, 1] : Fin 3 → ℕ) + d • ![2, 1, 1] =
          c • ![3, 3, 2] + (d - c) • ![2, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem (S.nsmul_mem h332 c) (S.nsmul_mem h211 (d - c))
    · by_cases hdiff : c - d = 1
      · have heq : c • (![1, 2, 1] : Fin 3 → ℕ) + d • ![2, 1, 1] =
            (d - 1) • ![3, 3, 2] + (![1, 2, 1] + ![3, 3, 2]) := by
          ext i; fin_cases i <;> simp <;> omega
        exact heq ▸ S.add_mem (S.nsmul_mem h332 (d - 1)) hstep
      · have heq : c • (![1, 2, 1] : Fin 3 → ℕ) + d • ![2, 1, 1] =
            d • ![3, 3, 2] + (c - d) • ![1, 2, 1] := by
          ext i; fin_cases i <;> simp <;> omega
        exact heq ▸ S.add_mem (S.nsmul_mem h332 d) (hc_mem (c - d) hdiff)
  have hab_ge12 : ∀ (n a b : ℕ), a + b = n → 12 ≤ a + b →
      a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] ∈ S := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro a b hn h12
    have h12' : 12 ≤ a + b := h12
    subst hn
    have h303 : (![3, 0, 3] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
    have h022 : (![0, 2, 2] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
    have h314 : (![3, 1, 4] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
    have h123 : (![1, 2, 3] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
    rcases eq_or_ne b 0 with rfl | hb0
    · simpa using ha_mem a (by omega) (by omega)
    rcases eq_or_ne b 1 with rfl | hb1
    · have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + 1 • ![0, 1, 1] =
          ![3, 1, 4] + (a - 3) • ![1, 0, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem h314 (ha_mem (a - 3) (by omega) (by omega))
    rcases eq_or_ne b 2 with rfl | hb2
    · have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + 2 • ![0, 1, 1] =
          2 • ![3, 1, 4] + (a - 6) • ![1, 0, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem (S.nsmul_mem h314 2) (ha_mem (a - 6) (by omega) (by omega))
    rcases eq_or_ne b 3 with rfl | hb3
    · have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + 3 • ![0, 1, 1] =
          ![3, 1, 4] + ![0, 2, 2] + (a - 3) • ![1, 0, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem (S.add_mem h314 h022) (ha_mem (a - 3) (by omega) (by omega))
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb_mem b (by omega)
    rcases eq_or_ne a 1 with rfl | ha1
    · have heq : 1 • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] =
          ![1, 2, 3] + (b - 2) • ![0, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem h123 (hb_mem (b - 2) (by omega))
    rcases eq_or_ne a 2 with rfl | ha2
    · have heq : 2 • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] =
          2 • ![1, 2, 3] + (b - 4) • ![0, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem (S.nsmul_mem h123 2) (hb_mem (b - 4) (by omega))
    rcases eq_or_ne a 3 with rfl | ha3
    · have heq : 3 • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] =
          3 • ![1, 2, 3] + (b - 6) • ![0, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem (S.nsmul_mem h123 3) (hb_mem (b - 6) (by omega))
    rcases eq_or_ne a 4 with rfl | ha4
    · have heq : 4 • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] =
          ![3, 1, 4] + ![1, 2, 3] + (b - 3) • ![0, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem (S.add_mem h314 h123) (hb_mem (b - 3) (by omega))
    rcases eq_or_ne a 5 with rfl | ha5
    · have heq : 5 • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] =
          ![3, 1, 4] + 2 • ![1, 2, 3] + (b - 5) • ![0, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem (S.add_mem h314 (S.nsmul_mem h123 2)) (hb_mem (b - 5) (by omega))
    have ha6 : 6 ≤ a := by omega
    have hb4 : 4 ≤ b := by omega
    have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] =
        ![0, 2, 2] + (a • ![1, 0, 1] + (b - 2) • ![0, 1, 1]) := by
      ext i; fin_cases i <;> simp <;> omega
    by_cases h14 : 14 ≤ a + b
    · exact heq ▸ S.add_mem h022 (ih _ (by omega) a (b - 2) rfl (by have := h12'; omega))
    · have ha_le9 : a ≤ 9 := by have h1 := h12'; have h2 := h14; omega
      rcases eq_or_ne a 6 with rfl | _
      · rcases eq_or_ne b 6 with rfl | _
        · exact (show 6 • (![1, 0, 1] : Fin 3 → ℕ) + 6 • ![0, 1, 1] =
              2 • ![3, 1, 4] + 2 • ![0, 2, 2] by decide) ▸
            S.add_mem (S.nsmul_mem h314 2) (S.nsmul_mem h022 2)
        · have hb7 : b = 7 := by have h1 := h12'; have h2 := h14; omega
          subst hb7
          exact (show 6 • (![1, 0, 1] : Fin 3 → ℕ) + 7 • ![0, 1, 1] =
              ![3, 1, 4] + 3 • ![1, 2, 3] by decide) ▸
            S.add_mem h314 (S.nsmul_mem h123 3)
      · rcases eq_or_ne a 7 with rfl | _
        · rcases eq_or_ne b 5 with rfl | _
          · exact (show 7 • (![1, 0, 1] : Fin 3 → ℕ) + 5 • ![0, 1, 1] =
                ![1, 2, 3] + ![0, 3, 3] + 2 • ![3, 0, 3] by decide) ▸
              S.add_mem (S.add_mem h123 (nonSimplicial_mem_of_mem_genList (by decide)))
                (S.nsmul_mem h303 2)
          · have hb6 : b = 6 := by have h1 := h12'; have h2 := h14; omega
            subst hb6
            exact (show 7 • (![1, 0, 1] : Fin 3 → ℕ) + 6 • ![0, 1, 1] =
                2 • ![3, 1, 4] + ![1, 2, 3] + ![0, 2, 2] by decide) ▸
              S.add_mem (S.add_mem (S.nsmul_mem h314 2) h123) h022
        · rcases eq_or_ne a 8 with rfl | _
          · rcases eq_or_ne b 4 with rfl | _
            · exact (show 8 • (![1, 0, 1] : Fin 3 → ℕ) + 4 • ![0, 1, 1] =
                  ![1, 2, 3] + ![0, 2, 2] + ![3, 0, 3] + ![4, 0, 4] by decide) ▸
                S.add_mem (S.add_mem (S.add_mem h123 h022) h303)
                  (nonSimplicial_mem_of_mem_genList (by decide))
            · have hb5 : b = 5 := by have h1 := h12'; have h2 := h14; omega
              subst hb5
              exact (show 8 • (![1, 0, 1] : Fin 3 → ℕ) + 5 • ![0, 1, 1] =
                  ![3, 1, 4] + ![1, 2, 3] + ![4, 0, 4] + ![0, 2, 2] by decide) ▸
                S.add_mem (S.add_mem (S.add_mem h314 h123)
                  (nonSimplicial_mem_of_mem_genList (by decide))) h022
          · have ha9 : a = 9 := by have h1 := h12'; have h2 := h14; omega
            have hb4' : b = 4 := by have h1 := h12'; have h2 := h14; omega
            subst ha9 hb4'
            exact (show 9 • (![1, 0, 1] : Fin 3 → ℕ) + 4 • ![0, 1, 1] =
                ![1, 2, 3] + ![0, 2, 2] + 2 • ![4, 0, 4] by decide) ▸
              S.add_mem (S.add_mem h123 h022)
                (S.nsmul_mem (nonSimplicial_mem_of_mem_genList (by decide)) 2)
  have habe_ge5 : ∀ (n a b e : ℕ), a + b = n → 5 ≤ e →
      a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + e • ![1, 1, 1] ∈ S := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro a b e hn he5; subst hn
    have h314 : (![3, 1, 4] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
    have h123 : (![1, 2, 3] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
    have h223 : (![2, 2, 3] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
    have ha14 : (![1, 0, 1] : Fin 3 → ℕ) + 4 • ![1, 1, 1] ∈ S :=
      (show (![1, 0, 1] : Fin 3 → ℕ) + 4 • ![1, 1, 1] = ![3, 0, 3] + ![2, 4, 2] by decide) ▸
        S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
          (nonSimplicial_mem_of_mem_genList (by decide))
    have ha24 : 2 • (![1, 0, 1] : Fin 3 → ℕ) + 4 • ![1, 1, 1] ∈ S :=
      (show 2 • (![1, 0, 1] : Fin 3 → ℕ) + 4 • ![1, 1, 1] = ![4, 0, 4] + ![2, 4, 2] by decide) ▸
        S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
          (nonSimplicial_mem_of_mem_genList (by decide))
    have hb13 : (![0, 1, 1] : Fin 3 → ℕ) + 3 • ![1, 1, 1] ∈ S :=
      (show (![0, 1, 1] : Fin 3 → ℕ) + 3 • ![1, 1, 1] =
          ![0, 2, 2] + ![2, 1, 1] + ![1, 1, 1] by decide) ▸
        S.add_mem (S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
          (nonSimplicial_mem_of_mem_genList (by decide))) he111
    by_cases hab3 : 3 ≤ a ∧ 1 ≤ b
    · have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + e • ![1, 1, 1] =
          ![3, 1, 4] + ((a - 3) • ![1, 0, 1] + (b - 1) • ![0, 1, 1] + e • ![1, 1, 1]) := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem h314 (ih _ (by omega) (a - 3) (b - 1) e rfl he5)
    by_cases hab2 : 1 ≤ a ∧ 2 ≤ b
    · have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + e • ![1, 1, 1] =
          ![1, 2, 3] + ((a - 1) • ![1, 0, 1] + (b - 2) • ![0, 1, 1] + e • ![1, 1, 1]) := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem h123 (ih _ (by omega) (a - 1) (b - 2) e rfl he5)
    rcases eq_or_ne a 0 with rfl | ha0
    · rcases eq_or_ne b 1 with rfl | hb1
      · have heq : 0 • (![1, 0, 1] : Fin 3 → ℕ) + 1 • ![0, 1, 1] + e • ![1, 1, 1] =
            (![0, 1, 1] + 3 • ![1, 1, 1]) + (e - 3) • ![1, 1, 1] := by
          ext i; fin_cases i <;> simp <;> omega
        exact heq ▸ S.add_mem hb13 (S.nsmul_mem he111 (e - 3))
      · exact (show 0 • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + e • ![1, 1, 1] =
            b • ![0, 1, 1] + e • ![1, 1, 1] by simp) ▸
          S.add_mem (hb_mem b hb1) (S.nsmul_mem he111 e)
    rcases eq_or_ne b 0 with rfl | hb0
    · rcases eq_or_ne a 1 with rfl | ha1
      · have heq : 1 • (![1, 0, 1] : Fin 3 → ℕ) + 0 • ![0, 1, 1] + e • ![1, 1, 1] =
            (![1, 0, 1] + 4 • ![1, 1, 1]) + (e - 4) • ![1, 1, 1] := by
          ext i; fin_cases i <;> simp <;> omega
        exact heq ▸ S.add_mem ha14 (S.nsmul_mem he111 (e - 4))
      · rcases eq_or_ne a 2 with rfl | ha2
        · have heq : 2 • (![1, 0, 1] : Fin 3 → ℕ) + 0 • ![0, 1, 1] + e • ![1, 1, 1] =
              (2 • ![1, 0, 1] + 4 • ![1, 1, 1]) + (e - 4) • ![1, 1, 1] := by
            ext i; fin_cases i <;> simp <;> omega
          exact heq ▸ S.add_mem ha24 (S.nsmul_mem he111 (e - 4))
        · exact (show a • (![1, 0, 1] : Fin 3 → ℕ) + 0 • ![0, 1, 1] + e • ![1, 1, 1] =
              a • ![1, 0, 1] + e • ![1, 1, 1] by simp) ▸
            S.add_mem (ha_mem a ha1 ha2) (S.nsmul_mem he111 e)
    have ha_le2 : a ≤ 2 := by omega
    have hb_eq1 : b = 1 := by omega
    subst hb_eq1
    rcases eq_or_ne a 1 with rfl | ha1
    · have heq : 1 • (![1, 0, 1] : Fin 3 → ℕ) + 1 • ![0, 1, 1] + e • ![1, 1, 1] =
          ![2, 2, 3] + (e - 1) • ![1, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem h223 (S.nsmul_mem he111 (e - 1))
    · have ha_eq2 : a = 2 := by omega
      subst ha_eq2
      have heq : 2 • (![1, 0, 1] : Fin 3 → ℕ) + 1 • ![0, 1, 1] + e • ![1, 1, 1] =
          ![2, 2, 3] + (![1, 0, 1] + 4 • ![1, 1, 1]) + (e - 5) • ![1, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ S.add_mem (S.add_mem h223 ha14) (S.nsmul_mem he111 (e - 5))
  have hnorm : ∀ (m a b c d e : ℕ), a + b + c + d = m → 16 ≤ a + b + c + d + e →
      a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + c • ![1, 2, 1] +
        d • ![2, 1, 1] + e • ![1, 1, 1] ∈ S := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro a b c d e hm hw16; subst hm
    by_cases hac : 1 ≤ a ∧ 1 ≤ c
    · have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + c • ![1, 2, 1] +
          d • ![2, 1, 1] + e • ![1, 1, 1] = (a - 1) • ![1, 0, 1] + b • ![0, 1, 1] +
          (c - 1) • ![1, 2, 1] + d • ![2, 1, 1] + (e + 2) • ![1, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ ih _ (by omega) (a - 1) b (c - 1) d (e + 2) rfl (by omega)
    by_cases hbd : 1 ≤ b ∧ 1 ≤ d
    · have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + c • ![1, 2, 1] +
          d • ![2, 1, 1] + e • ![1, 1, 1] = a • ![1, 0, 1] + (b - 1) • ![0, 1, 1] +
          c • ![1, 2, 1] + (d - 1) • ![2, 1, 1] + (e + 2) • ![1, 1, 1] := by
        ext i; fin_cases i <;> simp <;> omega
      exact heq ▸ ih _ (by omega) a (b - 1) c (d - 1) (e + 2) rfl (by omega)
    by_cases hcd : 1 ≤ c ∧ 1 ≤ d
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0
      have heq : 0 • (![1, 0, 1] : Fin 3 → ℕ) + 0 • ![0, 1, 1] + c • ![1, 2, 1] +
          d • ![2, 1, 1] + e • ![1, 1, 1] =
          (c • ![1, 2, 1] + d • ![2, 1, 1]) + e • ![1, 1, 1] := by
        ext i; fin_cases i <;> simp
      exact heq ▸ S.add_mem (hcd_all c d hcd.1 hcd.2) (S.nsmul_mem he111 e)
    rcases eq_or_ne c 0 with rfl | hc0
    · rcases eq_or_ne d 0 with rfl | hd0
      · have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + 0 • ![1, 2, 1] +
            0 • ![2, 1, 1] + e • ![1, 1, 1] =
            a • ![1, 0, 1] + b • ![0, 1, 1] + e • ![1, 1, 1] := by simp
        rw [heq]
        by_cases he5 : 5 ≤ e
        · exact habe_ge5 (a + b) a b e rfl he5
        · exact S.add_mem (hab_ge12 (a + b) a b rfl (by omega)) (S.nsmul_mem he111 e)
      · have hb0 : b = 0 := by omega
        subst hb0
        simp only [Nat.add_zero] at hw16
        have h211 : (![2, 1, 1] : Fin 3 → ℕ) ∈ S := nonSimplicial_mem_of_mem_genList (by decide)
        by_cases he5 : 5 ≤ e
        · have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + 0 • ![0, 1, 1] + 0 • ![1, 2, 1] +
              d • ![2, 1, 1] + e • ![1, 1, 1] =
              (a • ![1, 0, 1] + 0 • ![0, 1, 1] + e • ![1, 1, 1]) + d • ![2, 1, 1] := by
            ext i; fin_cases i <;> simp <;> omega
          exact heq ▸ S.add_mem (habe_ge5 a a 0 e rfl he5) (S.nsmul_mem h211 d)
        · have he_le4 : e ≤ 4 := by omega
          have heq : a • (![1, 0, 1] : Fin 3 → ℕ) + 0 • ![0, 1, 1] + 0 • ![1, 2, 1] +
              d • ![2, 1, 1] + e • ![1, 1, 1] =
              (a • ![1, 0, 1] + d • ![2, 1, 1]) + e • ![1, 1, 1] := by
            ext i; fin_cases i <;> simp
          have had_ge6 : a • (![1, 0, 1] : Fin 3 → ℕ) + d • ![2, 1, 1] ∈ S := by
            rcases eq_or_ne d 0 with rfl | hd0
            · simpa using ha_mem a (by omega) (by omega)
            rcases eq_or_ne d 1 with rfl | hd1
            · by_cases ha3 : a = 3
              · subst ha3
                exact (show 3 • (![1, 0, 1] : Fin 3 → ℕ) + 1 • ![2, 1, 1] = ![5, 1, 4] by decide) ▸
                  nonSimplicial_mem_of_mem_genList (by decide)
              · have heq1 : a • (![1, 0, 1] : Fin 3 → ℕ) + 1 • ![2, 1, 1] =
                    ![5, 1, 4] + (a - 3) • ![1, 0, 1] := by
                  ext i; fin_cases i <;> simp <;> omega
                exact heq1 ▸ S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
                  (ha_mem (a - 3) (by omega) (by omega))
            rcases eq_or_ne a 0 with rfl | ha0
            · simpa using S.nsmul_mem h211 d
            rcases eq_or_ne a 1 with rfl | ha1
            · by_cases hd4 : d = 4
              · subst hd4
                exact (show 1 • (![1, 0, 1] : Fin 3 → ℕ) + 4 • ![2, 1, 1] = ![9, 4, 5] by decide) ▸
                  nonSimplicial_mem_of_mem_genList (by decide)
              · have heq1 : 1 • (![1, 0, 1] : Fin 3 → ℕ) + d • ![2, 1, 1] =
                    ![9, 4, 5] + (d - 4) • ![2, 1, 1] := by
                  ext i; fin_cases i <;> simp <;> omega
                exact heq1 ▸ S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
                  (S.nsmul_mem h211 (d - 4))
            rcases eq_or_ne a 2 with rfl | ha2
            · have heq1 : 2 • (![1, 0, 1] : Fin 3 → ℕ) + d • ![2, 1, 1] =
                  2 • ![9, 4, 5] + (d - 8) • ![2, 1, 1] := by
                ext i; fin_cases i <;> simp <;> omega
              exact heq1 ▸ S.add_mem (S.nsmul_mem (nonSimplicial_mem_of_mem_genList (by decide)) 2)
                (S.nsmul_mem h211 (d - 8))
            exact S.add_mem (ha_mem a ha1 ha2) (S.nsmul_mem h211 d)
          exact heq ▸ S.add_mem had_ge6 (S.nsmul_mem he111 e)
    · have ha0 : a = 0 := by omega
      have hd0 : d = 0 := by omega
      subst ha0 hd0
      simp only [Nat.zero_add, Nat.add_zero] at hw16
      have hbc1_ge2 : ∀ k : ℕ, 2 ≤ k → k • (![0, 1, 1] : Fin 3 → ℕ) + 1 • ![1, 2, 1] ∈ S := by
        intro k hk2
        by_cases hk_eq2 : k = 2
        · subst hk_eq2
          exact (show 2 • (![0, 1, 1] : Fin 3 → ℕ) + 1 • ![1, 2, 1] = ![1, 4, 3] by decide) ▸
            nonSimplicial_mem_of_mem_genList (by decide)
        by_cases hk_eq3 : k = 3
        · subst hk_eq3
          exact (show 3 • (![0, 1, 1] : Fin 3 → ℕ) + 1 • ![1, 2, 1] = ![1, 5, 4] by decide) ▸
            nonSimplicial_mem_of_mem_genList (by decide)
        · have heq1 : k • (![0, 1, 1] : Fin 3 → ℕ) + 1 • ![1, 2, 1] =
              ![1, 4, 3] + (k - 2) • ![0, 1, 1] := by
            ext i; fin_cases i <;> simp <;> omega
          exact heq1 ▸ S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
            (hb_mem (k - 2) fun h ↦ hk_eq3 (by rw [← Nat.sub_add_cancel hk2, h]))
      by_cases he5 : 5 ≤ e
      · rcases eq_or_ne c 1 with rfl | hc1
        · rcases eq_or_ne b 0 with rfl | hb0
          · have hbc1 : (![1, 2, 1] : Fin 3 → ℕ) + 5 • ![1, 1, 1] ∈ S :=
              (show (![1, 2, 1] : Fin 3 → ℕ) + 5 • ![1, 1, 1] =
                  ![2, 4, 2] + ![2, 2, 3] + ![2, 1, 1] by decide) ▸
                S.add_mem (S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
                  (nonSimplicial_mem_of_mem_genList (by decide)))
                  (nonSimplicial_mem_of_mem_genList (by decide))
            have heq1 : 0 • (![1, 0, 1] : Fin 3 → ℕ) + 0 • ![0, 1, 1] + 1 • ![1, 2, 1] +
                0 • ![2, 1, 1] + e • ![1, 1, 1] =
                (![1, 2, 1] + 5 • ![1, 1, 1]) + (e - 5) • ![1, 1, 1] := by
              ext i; fin_cases i <;> simp <;> omega
            exact heq1 ▸ S.add_mem hbc1 (S.nsmul_mem he111 (e - 5))
          · rcases eq_or_ne b 1 with rfl | hb1
            · have he4 : 4 ≤ e := by have := he5; omega
              have hbc11 : (![0, 1, 1] : Fin 3 → ℕ) + ![1, 2, 1] + 4 • ![1, 1, 1] ∈ S :=
                (show (![0, 1, 1] : Fin 3 → ℕ) + ![1, 2, 1] + 4 • ![1, 1, 1] =
                    ![2, 4, 2] + ![2, 2, 3] + ![1, 1, 1] by decide) ▸
                  S.add_mem (S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
                    (nonSimplicial_mem_of_mem_genList (by decide))) he111
              have heq1 : 0 • (![1, 0, 1] : Fin 3 → ℕ) + 1 • ![0, 1, 1] + 1 • ![1, 2, 1] +
                  0 • ![2, 1, 1] + e • ![1, 1, 1] =
                  (![0, 1, 1] + ![1, 2, 1] + 4 • ![1, 1, 1]) + (e - 4) • ![1, 1, 1] := by
                ext i; fin_cases i <;> simp <;> omega
              exact heq1 ▸ S.add_mem hbc11 (S.nsmul_mem he111 (e - 4))
            · have heq1 : 0 • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + 1 • ![1, 2, 1] +
                  0 • ![2, 1, 1] + e • ![1, 1, 1] =
                  (b • ![0, 1, 1] + 1 • ![1, 2, 1]) + e • ![1, 1, 1] := by
                ext i; fin_cases i <;> simp
              exact heq1 ▸ S.add_mem (hbc1_ge2 b (by have h1 := hb0; have h2 := hb1; omega))
                (S.nsmul_mem he111 e)
        · have heq : 0 • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + c • ![1, 2, 1] +
              0 • ![2, 1, 1] + e • ![1, 1, 1] =
              (0 • ![1, 0, 1] + b • ![0, 1, 1] + e • ![1, 1, 1]) + c • ![1, 2, 1] := by
            ext i; fin_cases i <;> simp <;> omega
          exact heq ▸ S.add_mem (habe_ge5 (0 + b) 0 b e rfl he5) (hc_mem c hc1)
      · have he_le4 : e ≤ 4 := by omega
        have heq : 0 • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + c • ![1, 2, 1] +
            0 • ![2, 1, 1] + e • ![1, 1, 1] =
            (b • ![0, 1, 1] + c • ![1, 2, 1]) + e • ![1, 1, 1] := by
          ext i; fin_cases i <;> simp
        have hbc_ge6 : b • (![0, 1, 1] : Fin 3 → ℕ) + c • ![1, 2, 1] ∈ S := by
          rcases eq_or_ne c 1 with rfl | hc1
          · exact hbc1_ge2 b (by omega)
          rcases eq_or_ne b 0 with rfl | hb0
          · simpa using hc_mem c hc1
          rcases eq_or_ne b 1 with rfl | hb1
          · by_cases hc4 : c = 4
            · subst hc4
              exact (show 1 • (![0, 1, 1] : Fin 3 → ℕ) + 4 • ![1, 2, 1] = ![4, 9, 5] by decide) ▸
                nonSimplicial_mem_of_mem_genList (by decide)
            · have heq1 : 1 • (![0, 1, 1] : Fin 3 → ℕ) + c • ![1, 2, 1] =
                  ![4, 9, 5] + (c - 4) • ![1, 2, 1] := by
                ext i; fin_cases i <;> simp <;> omega
              exact heq1 ▸ S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
                (hc_mem (c - 4) (by omega))
          rcases eq_or_ne b 2 with rfl | hb2
          · by_cases hc9 : c = 9
            · subst hc9
              exact (show 2 • (![0, 1, 1] : Fin 3 → ℕ) + 9 • ![1, 2, 1] =
                  ![4, 9, 5] + ![5, 11, 6] by decide) ▸
                S.add_mem (nonSimplicial_mem_of_mem_genList (by decide))
                  (nonSimplicial_mem_of_mem_genList (by decide))
            · have heq1 : 2 • (![0, 1, 1] : Fin 3 → ℕ) + c • ![1, 2, 1] =
                  2 • ![4, 9, 5] + (c - 8) • ![1, 2, 1] := by
                ext i; fin_cases i <;> simp <;> omega
              exact heq1 ▸ S.add_mem (S.nsmul_mem (nonSimplicial_mem_of_mem_genList (by decide)) 2)
                (hc_mem (c - 8) (by omega))
          exact S.add_mem (hb_mem b hb1) (hc_mem c hc1)
        exact heq ▸ S.add_mem hbc_ge6 (S.nsmul_mem he111 e)
  obtain ⟨a, b, c, d, e, rfl⟩ := nonSimplicial_exists_generator_combo u hpyr
  have hz : a + b + c + d + e =
      ((a • (![1, 0, 1] : Fin 3 → ℕ) + b • ![0, 1, 1] + c • ![1, 2, 1] +
        d • ![2, 1, 1] + e • ![1, 1, 1] : Fin 3 → ℕ) 2) := by simp
  exact hnorm (a + b + c + d) a b c d e rfl (by omega)

private lemma nonSimplicial_isCSemigroup : IsCSemigroup nonSimplicialExampleSemigroup := by
  refine ⟨AddSubmonoid.isAddFG_iff.mpr ⟨nonSimplicialGenList.toFinset, ?_⟩, ?_⟩
  · ext x; simp [nonSimplicialExampleSemigroup_def, nonSimplicialGenList]
  · refine (((Set.finite_Iio 49).prod ((Set.finite_Iio 49).prod (Set.finite_Iio 16))).image
        (fun t : ℕ × ℕ × ℕ ↦ (![t.1, t.2.1, t.2.2] : Fin 3 → ℕ))).subset
      fun x ⟨hx_cone, hx_notS⟩ ↦ ?_
    rw [SetLike.mem_coe, nonSimplicial_mem_cone_iff] at hx_cone
    have hx_lt16 : x 2 < 16 := by
      by_contra hge16; exact hx_notS (nonSimplicial_h16_mem (by omega) hx_cone)
    rcases hx_cone with ⟨h1, h2, h3, h4⟩
    exact ⟨(x 0, x 1, x 2), ⟨by simp; omega, by simp; omega, hx_lt16⟩,
      by ext i; fin_cases i <;> rfl⟩

private def nonSimplicialRayGen (idx : Fin 4) : Fin 3 → ℕ :=
  match idx with | 0 => ![1, 0, 1] | 1 => ![0, 1, 1] | 2 => ![1, 2, 1] | 3 => ![2, 1, 1]

private noncomputable def nonSimplicialRayFace (idx : Fin 4) :
    SaturatedAddSubmonoid (coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) :=
  let mkFace (g : coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ)) → ℤ)
      (hnonneg : ∀ c : coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ)),
        c.1 2 ≤ c.1 0 + c.1 1 → c.1 1 ≤ c.1 2 + c.1 0 → c.1 0 + c.1 1 ≤ 3 * c.1 2 →
        c.1 0 ≤ c.1 2 + c.1 1 → 0 ≤ g c) (hadd : ∀ a b, g (a + b) = g a + g b) :=
    AddMonoidHom.kerFace (AddMonoidHom.mk' g hadd) fun c ↦
      let ⟨h1, h2, h3, h4⟩ := (nonSimplicial_mem_cone_iff c.1).mp c.2; hnonneg c h1 h2 h3 h4
  match idx with
  | 0 => mkFace (fun c ↦ 2 * (c.1 1 : ℤ) + (c.1 2 : ℤ) - (c.1 0 : ℤ))
      (fun _ _ _ _ _ ↦ by omega) (fun _ _ ↦ by simp; ring)
  | 1 => mkFace (fun c ↦ 2 * (c.1 0 : ℤ) + (c.1 2 : ℤ) - (c.1 1 : ℤ))
      (fun _ _ _ _ _ ↦ by omega) (fun _ _ ↦ by simp; ring)
  | 2 => mkFace (fun c ↦ 2 * (c.1 2 : ℤ) - (c.1 1 : ℤ))
      (fun _ _ _ _ _ ↦ by omega) (fun _ _ ↦ by simp; ring)
  | 3 => mkFace (fun c ↦ 2 * (c.1 2 : ℤ) - (c.1 0 : ℤ))
      (fun _ _ _ _ _ ↦ by omega) (fun _ _ ↦ by simp; ring)

private lemma mem_nonSimplicialRayFace_iff (idx : Fin 4)
    (c : coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) :
    c ∈ nonSimplicialRayFace idx ↔ ∃ k : ℕ, c.1 = k • nonSimplicialRayGen idx := by
  obtain ⟨v, hv⟩ := c
  obtain ⟨h1, h2, h3, h4⟩ := (nonSimplicial_mem_cone_iff v).mp hv
  fin_cases idx
  · change 2 * (v 1 : ℤ) + (v 2 : ℤ) - (v 0 : ℤ) = 0 ↔ ∃ k : ℕ, v = k • nonSimplicialRayGen 0
    refine ⟨fun heq ↦ ⟨v 2, funext fun i ↦ by
        fin_cases i <;> simp [nonSimplicialRayGen] <;> omega⟩,
      fun ⟨k, hk⟩ ↦ ?_⟩
    have h0 := congrFun hk 0; have h1' := congrFun hk 1; have h2' := congrFun hk 2
    simp [nonSimplicialRayGen] at h0 h1' h2' ⊢; omega
  · change 2 * (v 0 : ℤ) + (v 2 : ℤ) - (v 1 : ℤ) = 0 ↔ ∃ k : ℕ, v = k • nonSimplicialRayGen 1
    refine ⟨fun heq ↦ ⟨v 2, funext fun i ↦ by
        fin_cases i <;> simp [nonSimplicialRayGen] <;> omega⟩,
      fun ⟨k, hk⟩ ↦ ?_⟩
    have h0 := congrFun hk 0; have h1' := congrFun hk 1; have h2' := congrFun hk 2
    simp [nonSimplicialRayGen] at h0 h1' h2' ⊢; omega
  · change 2 * (v 2 : ℤ) - (v 1 : ℤ) = 0 ↔ ∃ k : ℕ, v = k • nonSimplicialRayGen 2
    refine ⟨fun heq ↦ ⟨v 2, funext fun i ↦ by
        fin_cases i <;> simp [nonSimplicialRayGen] <;> omega⟩,
      fun ⟨k, hk⟩ ↦ ?_⟩
    have h0 := congrFun hk 0; have h1' := congrFun hk 1; have h2' := congrFun hk 2
    simp [nonSimplicialRayGen] at h0 h1' h2' ⊢; omega
  · change 2 * (v 2 : ℤ) - (v 0 : ℤ) = 0 ↔ ∃ k : ℕ, v = k • nonSimplicialRayGen 3
    refine ⟨fun heq ↦ ⟨v 2, funext fun i ↦ by
        fin_cases i <;> simp [nonSimplicialRayGen] <;> omega⟩,
      fun ⟨k, hk⟩ ↦ ?_⟩
    have h0 := congrFun hk 0; have h1' := congrFun hk 1; have h2' := congrFun hk 2
    simp [nonSimplicialRayGen] at h0 h1' h2' ⊢; omega

private lemma nonSimplicialRayFace_dim (idx : Fin 4) :
    AffineAddMonoid.dim (nonSimplicialRayFace idx) = 1 := by
  have _ : AddMonoid.FG (coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) :=
    (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (coneOfSet_fg_of_fg nonSimplicial_isCSemigroup.1)
  have hgen_cone : nonSimplicialRayGen idx ∈
      coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ)) :=
    (nonSimplicial_mem_cone_iff _).mpr (by fin_cases idx <;> simp [inNonSimplicialPyramid,
      nonSimplicialRayGen])
  have hgen_ne : nonSimplicialRayGen idx ≠ 0 := by fin_cases idx <;> decide
  exact dim_eq_one_of_cyclic_torsionFree
    ⟨⟨nonSimplicialRayGen idx, hgen_cone⟩, (mem_nonSimplicialRayFace_iff idx _).mpr ⟨1, by simp⟩⟩
    (fun a ↦ by
      obtain ⟨k, hk⟩ := (mem_nonSimplicialRayFace_iff idx a.1).mp a.2
      exact ⟨k, Subtype.ext (Subtype.ext hk)⟩)
    (fun k hk ↦ (nsmul_eq_zero_iff_left hgen_ne).mp
      (congrArg Subtype.val (congrArg Subtype.val hk)))

private noncomputable def nonSimplicialRay (idx : Fin 4) :
    ExtremalRay nonSimplicialExampleSemigroup :=
  ⟨nonSimplicialRayFace idx, nonSimplicialRayFace_dim idx⟩

private lemma nonSimplicialRay_injective : Injective nonSimplicialRay := by
  intro i j hij
  have hgen_cone : nonSimplicialRayGen i ∈
      coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ)) := by
    rw [nonSimplicial_mem_cone_iff]
    fin_cases i <;> simp [inNonSimplicialPyramid, nonSimplicialRayGen]
  have hface_eq : nonSimplicialRayFace i = nonSimplicialRayFace j := congrArg Subtype.val hij
  have hmem_j : (⟨nonSimplicialRayGen i, hgen_cone⟩ :
      coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) ∈ nonSimplicialRayFace j := by
    rw [← hface_eq]; exact (mem_nonSimplicialRayFace_iff i _).mpr ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := (mem_nonSimplicialRayFace_iff j _).mp hmem_j
  fin_cases i <;> fin_cases j <;> simp [nonSimplicialRayGen] at hk <;> try rfl
  all_goals omega

private lemma nonSimplicialRay_surjective : Surjective nonSimplicialRay := by
  intro τ; have _ : AddMonoid.FG (coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) :=
    (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (coneOfSet_fg_of_fg nonSimplicial_isCSemigroup.1)
  obtain ⟨e, heτ, he0, _⟩ := exists_primitive_generator_extremalRay nonSimplicial_isCSemigroup.1 τ
  obtain ⟨ec, hec_mem, rfl⟩ := heτ
  rcases (nonSimplicial_mem_cone_iff ec.1).mp ec.2 with ⟨h1, h2, h3, h4⟩
  have hgen_cone : ∀ idx : Fin 4, nonSimplicialRayGen idx ∈
      coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ)) := fun idx ↦
    (nonSimplicial_mem_cone_iff _).mpr (by fin_cases idx <;> simp [inNonSimplicialPyramid,
      nonSimplicialRayGen])
  have hreach : ∀ idx : Fin 4,
      (⟨nonSimplicialRayGen idx, hgen_cone idx⟩ :
        coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) ∈ τ.1 →
      nonSimplicialRay idx = τ := by
    intro idx hgenτ
    have hle : nonSimplicialRayFace idx ≤ τ.1 := by
      intro c hc; obtain ⟨k, hk⟩ := (mem_nonSimplicialRayFace_iff idx c).mp hc
      rw [show c = k • ⟨nonSimplicialRayGen idx, hgen_cone idx⟩ from Subtype.ext hk]
      exact τ.1.nsmul_mem hgenτ k
    apply Subtype.ext; by_contra hne
    have hlt := SaturatedAddSubmonoid.dim_lt_of_lt (lt_of_le_of_ne hle hne)
    rw [nonSimplicialRayFace_dim idx, τ.2] at hlt; omega
  have hmem_face_of_ray : ∀ idx : Fin 4, nonSimplicialRay idx = τ →
      ∃ k : ℕ, ec.1 = k • nonSimplicialRayGen idx := by
    intro idx hray; have hface_eq : nonSimplicialRayFace idx = τ.1 := congrArg Subtype.val hray
    exact (mem_nonSimplicialRayFace_iff idx ec).mp (hface_eq ▸ hec_mem)
  have hz_pos : 1 ≤ ec.1 2 := by
    by_contra hlt; exact he0 (by ext i; fin_cases i <;> simp <;> omega)
  have hpos_ray : ∀ idx : Fin 4, ec.1 = ec.1 2 • nonSimplicialRayGen idx →
      nonSimplicialRay idx = τ := by
    intro idx heq; refine hreach idx ?_
    have hsplit : (⟨nonSimplicialRayGen idx, hgen_cone idx⟩ :
        coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) +
        (ec.1 2 - 1) • ⟨nonSimplicialRayGen idx, hgen_cone idx⟩ = ec := by
      apply Subtype.ext
      change nonSimplicialRayGen idx + (ec.1 2 - 1) • nonSimplicialRayGen idx = ec.1
      rw [← succ_nsmul', Nat.sub_add_cancel hz_pos, ← heq]
    exact (τ.1.addSaturated (hsplit ▸ hec_mem)).1
  have hcontra_edge : ∀ (idx : Fin 4) (rem : Fin 3 → ℕ),
      inNonSimplicialPyramid rem → nonSimplicialRayGen idx + rem = ec.1 →
      (∀ k : ℕ, ec.1 = k • nonSimplicialRayGen idx → False) → False := fun idx rem hp hadd hno ↦ by
    have hsplit : (⟨nonSimplicialRayGen idx, hgen_cone idx⟩ :
        coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) +
        ⟨rem, (nonSimplicial_mem_cone_iff rem).mpr hp⟩ = ec := Subtype.ext hadd
    obtain ⟨k, hk⟩ := hmem_face_of_ray idx (hreach idx (τ.1.addSaturated (hsplit ▸ hec_mem)).1)
    exact hno k hk
  by_cases h_ray0 : ec.1 1 = 0 ∧ ec.1 0 = ec.1 2
  · exact ⟨0, hpos_ray 0 (by ext i; fin_cases i <;> simp [nonSimplicialRayGen] <;> omega)⟩
  by_cases h_ray1 : ec.1 0 = 0 ∧ ec.1 1 = ec.1 2
  · exact ⟨1, hpos_ray 1 (by ext i; fin_cases i <;> simp [nonSimplicialRayGen] <;> omega)⟩
  by_cases h_ray2 : ec.1 1 = 2 * ec.1 2
  · exact ⟨2, hpos_ray 2 (by ext i; fin_cases i <;> simp [nonSimplicialRayGen] <;> omega)⟩
  by_cases h_ray3 : ec.1 0 = 2 * ec.1 2
  · exact ⟨3, hpos_ray 3 (by ext i; fin_cases i <;> simp [nonSimplicialRayGen] <;> omega)⟩
  exfalso
  by_cases hc4 : ec.1 0 + ec.1 1 = 3 * ec.1 2
  · refine hcontra_edge 2 ![ec.1 0 - 1, ec.1 1 - 2, ec.1 2 - 1]
      ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
      (by ext i; fin_cases i <;> simp [nonSimplicialRayGen] <;> omega) fun k hk ↦ ?_
    have h1' := congrFun hk 1; have h2' := congrFun hk 2
    simp [nonSimplicialRayGen] at h1' h2'; omega
  by_cases hc2 : ec.1 1 = ec.1 2 + ec.1 0
  · refine hcontra_edge 1 ![ec.1 0, ec.1 1 - 1, ec.1 2 - 1]
      ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
      (by ext i; fin_cases i <;> simp [nonSimplicialRayGen] <;> omega) fun k hk ↦ ?_
    have h0' := congrFun hk 0; simp [nonSimplicialRayGen] at h0'; omega
  by_cases hc13 : ec.1 2 = ec.1 0 + ec.1 1 ∨ ec.1 0 = ec.1 2 + ec.1 1
  · refine hcontra_edge 0 ![ec.1 0 - 1, ec.1 1, ec.1 2 - 1]
      ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
      (by ext i; fin_cases i <;> simp [nonSimplicialRayGen] <;> omega) fun k hk ↦ ?_
    have h1' := congrFun hk 1; simp [nonSimplicialRayGen] at h1'; omega
  have h111_cone : (![1, 1, 1] : Fin 3 → ℕ) ∈
      coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ)) :=
    (nonSimplicial_mem_cone_iff _).mpr (by simp [inNonSimplicialPyramid])
  have hsplit111 : (⟨![1, 1, 1], h111_cone⟩ :
      coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) +
      ⟨![ec.1 0 - 1, ec.1 1 - 1, ec.1 2 - 1],
        (nonSimplicial_mem_cone_iff _).mpr
          ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩⟩ = ec := by
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> omega
  have h111τ := (τ.1.addSaturated (hsplit111 ▸ hec_mem)).1
  have h2_111 : (⟨nonSimplicialRayGen 0, hgen_cone 0⟩ :
      coneOfSet (nonSimplicialExampleSemigroup : Set (Fin 3 → ℕ))) +
      ⟨nonSimplicialRayGen 2, hgen_cone 2⟩ = 2 • ⟨![1, 1, 1], h111_cone⟩ :=
    Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  obtain ⟨k, hk⟩ := hmem_face_of_ray 0
    (hreach 0 (τ.1.addSaturated (h2_111 ▸ τ.1.nsmul_mem h111τ 2)).1)
  have h1' := congrFun hk 1; simp [nonSimplicialRayGen] at h1'; omega

private noncomputable def nonSimplicialRayEquiv :
    Fin 4 ≃ ExtremalRay nonSimplicialExampleSemigroup :=
  Equiv.ofBijective nonSimplicialRay ⟨nonSimplicialRay_injective, nonSimplicialRay_surjective⟩

private lemma nonSimplicial_rec {P : (Fin 3 → ℕ) → Prop}
    (hmem : ∀ g ∈ ({![3, 0, 3], ![4, 0, 4], ![5, 0, 5], ![0, 2, 2], ![0, 3, 3], ![2, 4, 2],
      ![3, 6, 3], ![2, 1, 1], ![1, 1, 1], ![3, 3, 2], ![2, 2, 3], ![3, 1, 4], ![1, 2, 3],
      ![1, 4, 3], ![1, 5, 4], ![4, 9, 5], ![5, 11, 6], ![5, 1, 4], ![6, 1, 5], ![9, 4, 5],
      ![11, 5, 6]} : Set (Fin 3 → ℕ)), P g) (h0 : P 0) (hadd : ∀ a b,
      a ∈ nonSimplicialExampleSemigroup → b ∈ nonSimplicialExampleSemigroup →
      P a → P b → P (a + b))
    {u : Fin 3 → ℕ} (hu : u ∈ nonSimplicialExampleSemigroup) : P u :=
  AddSubmonoid.closure_induction hmem h0 (fun a b ha hb iha ihb ↦ hadd a b ha hb iha ihb) hu

private lemma nonSimplicial_z_le_one {u : Fin 3 → ℕ}
    (hu : u ∈ nonSimplicialExampleSemigroup) (hz : u 2 ≤ 1) :
    u = 0 ∨ u = ![2, 1, 1] ∨ u = ![1, 1, 1] := by
  refine @nonSimplicial_rec (fun u ↦ u 2 ≤ 1 → u = 0 ∨ u = ![2, 1, 1] ∨ u = ![1, 1, 1])
    (fun g hg hz ↦ ?_) (fun _ ↦ Or.inl rfl) (fun a b _ _ iha ihb hz ↦ ?_) u hu hz
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at hz ⊢
  · rcases iha (by simp at hz; omega) with rfl | rfl | rfl <;>
      rcases ihb (by simp at hz; omega) with rfl | rfl | rfl <;> simp at hz ⊢

private lemma nonSimplicial_y_eq_zero {u : Fin 3 → ℕ}
    (hu : u ∈ nonSimplicialExampleSemigroup) (hy : u 1 = 0) : u 0 = u 2 := by
  refine @nonSimplicial_rec (fun u ↦ u 1 = 0 → u 0 = u 2)
    (fun g hg hy ↦ ?_) (fun _ ↦ rfl) (fun a b _ _ iha ihb hy ↦ ?_) u hu hy
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at hy ⊢
  · simp only [Fin.isValue, Pi.add_apply, Nat.add_eq_zero_iff] at hy ⊢
    have := iha hy.1; have := ihb hy.2; omega

private lemma nonSimplicial_y_le_two {u : Fin 3 → ℕ}
    (hu : u ∈ nonSimplicialExampleSemigroup) :
    (u 1 = 0 → u 2 = 0 ∨ 3 ≤ u 2) ∧ (u 1 = 1 → u 2 = 1 ∨ 4 ≤ u 2) ∧ (u 1 = 2 → 2 ≤ u 2) := by
  refine @nonSimplicial_rec (fun u ↦ (u 1 = 0 → u 2 = 0 ∨ 3 ≤ u 2) ∧
    (u 1 = 1 → u 2 = 1 ∨ 4 ≤ u 2) ∧ (u 1 = 2 → 2 ≤ u 2)) (fun g hg ↦ ?_) (by simp)
    (fun a b _ _ ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩ ↦ ?_) u hu
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [Fin.isValue, Pi.add_apply, Nat.add_eq_zero_iff] at h ⊢
      rcases ha0 h.1 with h1 | h1 <;> rcases hb0 h.2 with h2 | h2 <;> omega
    · simp only [Fin.isValue, Pi.add_apply] at h ⊢
      rcases Nat.eq_zero_or_pos (a 1) with ha_z | _
      · rcases ha0 ha_z with h1 | h1 <;> rcases hb1 (by omega) with h2 | h2 <;> omega
      · rcases ha1 (by omega) with h1 | h1 <;> rcases hb0 (by omega) with h2 | h2 <;> omega
    · simp only [Fin.isValue, Pi.add_apply] at h ⊢
      rcases Nat.eq_zero_or_pos (a 1) with ha_z | _; · have := hb2 (by omega); omega
      rcases Nat.eq_zero_or_pos (b 1) with hb_z | _; · have := ha2 (by omega); omega
      rcases ha1 (by omega) with h1 | h1 <;> rcases hb1 (by omega) with h2 | h2 <;> omega

private def nonSimplicialYgtZSet (u : Fin 3 → ℕ) : Prop :=
  u = ![2, 4, 2] ∨ u = ![3, 6, 3] ∨ u = ![4, 5, 3] ∨ u = ![3, 5, 3] ∨
    u = ![3, 3, 2] ∨ u = ![5, 4, 3] ∨ u = ![4, 4, 3] ∨ u = ![1, 4, 3]

private lemma nonSimplicial_y_gt_z {u : Fin 3 → ℕ}
    (hu : u ∈ nonSimplicialExampleSemigroup) (hgt : u 2 < u 1) (hz : u 2 ≤ 3) :
    u = ![2, 4, 2] ∨ u = ![3, 6, 3] ∨ u = ![4, 5, 3] ∨ u = ![3, 5, 3] ∨
      u = ![3, 3, 2] ∨ u = ![5, 4, 3] ∨ u = ![4, 4, 3] ∨ u = ![1, 4, 3] := by
  change nonSimplicialYgtZSet u
  refine @nonSimplicial_rec (fun u ↦ u 2 < u 1 → u 2 ≤ 3 → nonSimplicialYgtZSet u)
    (fun g hg hgt hz ↦ ?_) (by simp) (fun a b ha hb iha ihb hgt hz ↦ ?_) u hu hgt hz
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [nonSimplicialYgtZSet] at hgt hz ⊢
  · have hstep : ∀ x y : Fin 3 → ℕ, (x + y) 2 ≤ 3 → y ∈ nonSimplicialExampleSemigroup →
        nonSimplicialYgtZSet x → nonSimplicialYgtZSet (x + y) := fun x y hxy hy hPx ↦ by
      have hy0 : x 2 = 3 → y = 0 := fun hx3 ↦ by
        rcases nonSimplicial_z_le_one hy (by simp [hx3] at hxy; omega) with rfl | rfl | rfl <;>
          simp [hx3] at hxy ⊢
      rcases hPx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        try (obtain rfl := hy0 rfl; simp [nonSimplicialYgtZSet])
      all_goals
        rcases nonSimplicial_z_le_one hy (by simp at hxy; omega) with rfl | rfl | rfl <;>
          simp [nonSimplicialYgtZSet] at hxy ⊢
    by_cases ha_gt : a 2 < a 1; · exact hstep a b hz hb (iha ha_gt (by simp at hz; omega))
    have hb_gt : b 2 < b 1 := (by simp at hgt; omega); rw [add_comm]
    exact hstep b a (by simpa [add_comm] using hz) ha (ihb hb_gt (by simp at hz; omega))

private def nonSimplicialDeg (u : Fin 3 → ℕ) : ℕ := u 0 + u 1 - u 2

private def nonSimplicialInv546 (u : Fin 3 → ℕ) : Prop :=
  (nonSimplicialDeg u = 0 →
    u = 0 ∨ (u 1 + 3 ≤ u 0 ∧ 3 ≤ u 2) ∨ (u 1 + 2 ≤ u 0 ∧ 4 ≤ u 2) ∨
      (u 0 + 1 ≤ u 1 ∧ 2 ≤ u 2) ∨ 5 ≤ u 2) ∧
  (nonSimplicialDeg u = 1 →
    (u 0 = u 1 ∧ 1 ≤ u 2 ∧ u 2 ≤ 3) ∨
      (u 1 + 3 ≤ u 0 ∧ 4 ≤ u 2) ∨ (u 1 + 2 ≤ u 0 ∧ 5 ≤ u 2) ∨
      (u 0 + 1 ≤ u 1 ∧ 3 ≤ u 2) ∨ 6 ≤ u 2) ∧
  (nonSimplicialDeg u = 2 →
    u = ![2, 1, 1] ∨ (u 0 = u 1 ∧ 2 ≤ u 2) ∨
      (u 1 + 3 ≤ u 0 ∧ 4 ≤ u 2) ∨ (u 0 ≤ u 1 ∧ 3 ≤ u 2) ∨ 6 ≤ u 2) ∧
  (nonSimplicialDeg u = 3 →
    (u 0 = u 1 ∧ 3 ≤ u 2) ∨ (u 0 = u 1 + 1 ∧ 2 ≤ u 2 ∧ u 2 ≤ 4) ∨
      (u 1 + 3 ≤ u 0 ∧ 5 ≤ u 2) ∨ (u 0 ≤ u 1 ∧ 4 ≤ u 2) ∨ 7 ≤ u 2)

private lemma nonSimplicialInv546_add {x y : Fin 3 → ℕ}
    (hx_ge : x 2 ≤ x 0 + x 1) (hy_ge : y 2 ≤ y 0 + y 1)
    (hQx : nonSimplicialInv546 x) (hQy : nonSimplicialInv546 y) :
    nonSimplicialInv546 (x + y) := by
  have hdeg : nonSimplicialDeg (x + y) = nonSimplicialDeg x + nonSimplicialDeg y := by
    dsimp only [nonSimplicialDeg, Pi.add_apply]; omega
  rcases hQx with ⟨hx0, hx1, hx2, hx3⟩
  rcases hQy with ⟨hy0, hy1, hy2, hy3⟩
  have h00 : nonSimplicialDeg x = 0 → nonSimplicialDeg y = 0 →
      (x + y) = 0 ∨ ((x + y) 1 + 3 ≤ (x + y) 0 ∧ 3 ≤ (x + y) 2) ∨
      ((x + y) 1 + 2 ≤ (x + y) 0 ∧ 4 ≤ (x + y) 2) ∨
      ((x + y) 0 + 1 ≤ (x + y) 1 ∧ 2 ≤ (x + y) 2) ∨ 5 ≤ (x + y) 2 := fun dx dy ↦ by
    rcases hx0 dx with rfl | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | h1a
    · rcases hy0 dy with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;> simp <;> omega
    all_goals
      rcases hy0 dy with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;> simp <;> omega
  have h01 : ∀ u v : Fin 3 → ℕ, nonSimplicialInv546 u → nonSimplicialInv546 v →
      nonSimplicialDeg u = 0 → nonSimplicialDeg v = 1 →
      ((u + v) 0 = (u + v) 1 ∧ 1 ≤ (u + v) 2 ∧ (u + v) 2 ≤ 3) ∨
      ((u + v) 1 + 3 ≤ (u + v) 0 ∧ 4 ≤ (u + v) 2) ∨
      ((u + v) 1 + 2 ≤ (u + v) 0 ∧ 5 ≤ (u + v) 2) ∨
      ((u + v) 0 + 1 ≤ (u + v) 1 ∧ 3 ≤ (u + v) 2) ∨ 6 ≤ (u + v) 2 :=
    fun u v ⟨hu0, _, _, _⟩ ⟨_, hv1, _, _⟩ du dv ↦ by
      rcases hu0 du with rfl | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | h1a
      · rcases hv1 dv with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;>
          simp <;> omega
      all_goals
        rcases hv1 dv with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;>
          simp <;> omega
  have h02 : ∀ u v : Fin 3 → ℕ, nonSimplicialInv546 u → nonSimplicialInv546 v →
      nonSimplicialDeg u = 0 → nonSimplicialDeg v = 2 →
      u + v = ![2, 1, 1] ∨ ((u + v) 0 = (u + v) 1 ∧ 2 ≤ (u + v) 2) ∨
      ((u + v) 1 + 3 ≤ (u + v) 0 ∧ 4 ≤ (u + v) 2) ∨
      ((u + v) 0 ≤ (u + v) 1 ∧ 3 ≤ (u + v) 2) ∨ 6 ≤ (u + v) 2 :=
    fun u v ⟨hu0, _, _, _⟩ ⟨_, _, hv2, _⟩ du dv ↦ by
      rcases hu0 du with rfl | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | h1a
      · rcases hv2 dv with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;> simp <;> omega
      all_goals
        rcases hv2 dv with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;> simp <;> omega
  have h11 : nonSimplicialDeg x = 1 → nonSimplicialDeg y = 1 →
      (x + y) = ![2, 1, 1] ∨ ((x + y) 0 = (x + y) 1 ∧ 2 ≤ (x + y) 2) ∨
      ((x + y) 1 + 3 ≤ (x + y) 0 ∧ 4 ≤ (x + y) 2) ∨
      ((x + y) 0 ≤ (x + y) 1 ∧ 3 ≤ (x + y) 2) ∨ 6 ≤ (x + y) 2 := fun dx dy ↦ by
    rcases hx1 dx with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | h1a <;>
      rcases hy1 dy with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;>
      simp <;> omega
  have h03 : ∀ u v : Fin 3 → ℕ, nonSimplicialInv546 u → nonSimplicialInv546 v →
      nonSimplicialDeg u = 0 → nonSimplicialDeg v = 3 →
      ((u + v) 0 = (u + v) 1 ∧ 3 ≤ (u + v) 2) ∨
      ((u + v) 0 = (u + v) 1 + 1 ∧ 2 ≤ (u + v) 2 ∧ (u + v) 2 ≤ 4) ∨
      ((u + v) 1 + 3 ≤ (u + v) 0 ∧ 5 ≤ (u + v) 2) ∨
      ((u + v) 0 ≤ (u + v) 1 ∧ 4 ≤ (u + v) 2) ∨ 7 ≤ (u + v) 2 :=
    fun u v ⟨hu0, _, _, _⟩ ⟨_, _, _, hv3⟩ du dv ↦ by
      rcases hu0 du with rfl | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | h1a
      · rcases hv3 dv with ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;>
          simp <;> omega
      all_goals
        rcases hv3 dv with ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;>
          simp <;> omega
  have h12 : ∀ u v : Fin 3 → ℕ, nonSimplicialInv546 u → nonSimplicialInv546 v →
      nonSimplicialDeg u = 1 → nonSimplicialDeg v = 2 →
      ((u + v) 0 = (u + v) 1 ∧ 3 ≤ (u + v) 2) ∨
      ((u + v) 0 = (u + v) 1 + 1 ∧ 2 ≤ (u + v) 2 ∧ (u + v) 2 ≤ 4) ∨
      ((u + v) 1 + 3 ≤ (u + v) 0 ∧ 5 ≤ (u + v) 2) ∨
      ((u + v) 0 ≤ (u + v) 1 ∧ 4 ≤ (u + v) 2) ∨ 7 ≤ (u + v) 2 :=
    fun u v ⟨_, hu1, _, _⟩ ⟨_, _, hv2, _⟩ du dv ↦ by
      rcases hu1 du with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | h1a <;>
        rcases hv2 dv with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2a <;> simp <;> omega
  have hQx' : nonSimplicialInv546 x := ⟨hx0, hx1, hx2, hx3⟩
  have hQy' : nonSimplicialInv546 y := ⟨hy0, hy1, hy2, hy3⟩
  refine ⟨fun h ↦ h00 (by omega) (by omega),
    fun h ↦ by
      by_cases dx0 : nonSimplicialDeg x = 0
      · exact h01 x y hQx' hQy' dx0 (by omega)
      · rw [add_comm]; exact h01 y x hQy' hQx' (by omega) (by omega),
    fun h ↦ by
      by_cases dx0 : nonSimplicialDeg x = 0
      · exact h02 x y hQx' hQy' dx0 (by omega)
      by_cases dx1 : nonSimplicialDeg x = 1
      · exact h11 dx1 (by omega)
      · rw [add_comm]; exact h02 y x hQy' hQx' (by omega) (by omega),
    fun h ↦ by
      by_cases dx0 : nonSimplicialDeg x = 0
      · exact h03 x y hQx' hQy' dx0 (by omega)
      by_cases dx1 : nonSimplicialDeg x = 1
      · exact h12 x y hQx' hQy' dx1 (by omega)
      by_cases dx2 : nonSimplicialDeg x = 2
      · rw [add_comm]; exact h12 y x hQy' hQx' (by omega) dx2
      · rw [add_comm]; exact h03 y x hQy' hQx' (by omega) (by omega)⟩

private lemma nonSimplicialInv546_mem {u : Fin 3 → ℕ} (hu : u ∈ nonSimplicialExampleSemigroup) :
    nonSimplicialInv546 u :=
  @nonSimplicial_rec nonSimplicialInv546
    (fun g hg ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      dsimp only [nonSimplicialInv546, nonSimplicialDeg]
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp)
    (by dsimp only [nonSimplicialInv546, nonSimplicialDeg]; simp)
    (fun x y hx hy hQx hQy ↦ nonSimplicialInv546_add
      ((nonSimplicial_mem_cone_iff x).mp (subset_coneOfSet _ hx)).1
      ((nonSimplicial_mem_cone_iff y).mp (subset_coneOfSet _ hy)).1
      hQx hQy) u hu

private lemma nonSimplicial_notMem_546 :
    (![5, 4, 6] : Fin 3 → ℕ) ∉ nonSimplicialExampleSemigroup := fun hmem ↦ by
  have hQ := nonSimplicialInv546_mem hmem; simp [nonSimplicialInv546, nonSimplicialDeg] at hQ

private lemma nonSimplicial_notMem_485 :
    (![4, 8, 5] : Fin 3 → ℕ) ∉ nonSimplicialExampleSemigroup := by
  let R : (Fin 3 → ℕ) → Prop :=
    fun u ↦ u 2 ≤ 5 → u 2 + 3 ≤ u 1 → u = ![3, 8, 5] ∨ u 2 ≤ u 0 ∨ 9 ≤ u 1
  have hinv : ∀ u ∈ nonSimplicialExampleSemigroup, R u := fun u hu ↦ @nonSimplicial_rec R
    (fun g hg ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg; dsimp only [R]
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp)
    (by dsimp only [R]; simp) (fun a b ha hb hRa hRb hz hdiff ↦ by
      have hstepR : ∀ u w : Fin 3 → ℕ, u ∈ nonSimplicialExampleSemigroup →
          w ∈ nonSimplicialExampleSemigroup → (u + w) 2 ≤ 5 → (u + w) 2 + 3 ≤ (u + w) 1 →
          R u → u 2 + 3 ≤ u 1 → u + w = ![3, 8, 5] ∨ (u + w) 2 ≤ (u + w) 0 ∨ 9 ≤ (u + w) 1 := by
        intro u w hu hw hzw hdw hRu hu3
        have hu_h2 := ((nonSimplicial_mem_cone_iff u).mp (subset_coneOfSet _ hu)).2.1
        have hu_h3 := ((nonSimplicial_mem_cone_iff u).mp (subset_coneOfSet _ hu)).2.2.1
        rcases hRu (by simp at hzw; omega) hu3 with rfl | hu0 | hu9
        · rcases nonSimplicial_z_le_one hw (by simp at hzw; omega) with rfl | rfl | rfl
          · exact Or.inl (by simp)
          all_goals simp at hzw
        · by_cases hw1 : w 2 ≤ 1
          · rcases nonSimplicial_z_le_one hw hw1 with rfl | rfl | rfl <;>
              exact Or.inr (Or.inl (by simp at hzw ⊢; omega))
          have hu23 : u 2 < u 1 ∧ u 2 ≤ 3 := by simp at hzw hu_h2 hu_h3; omega
          rcases nonSimplicial_y_gt_z hu hu23.1 hu23.2 with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · by_cases hw_gt : w 2 < w 1
            · rcases nonSimplicial_y_gt_z hw hw_gt (by simp at hzw; omega) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hzw hdw ⊢
            · simp at hdw; omega
          · have hw2 : w 2 = 2 := by simp at hzw; omega
            have hw_h2 := ((nonSimplicial_mem_cone_iff w).mp (subset_coneOfSet _ hw)).2.1
            simp at hdw
            by_cases hw0_z : w 0 = 0
            · have hw1_2 : w 1 = 2 := by omega
              exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [hw0_z, hw1_2, hw2])
            · by_cases hw0_ge2 : 2 ≤ w 0
              · exact Or.inr (Or.inl (by simp; omega))
              · have hw0_1 : w 0 = 1 := by omega
                by_cases hw1_gt2 : 2 < w 1
                · rcases nonSimplicial_y_gt_z hw (by omega) (by omega) with
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    simp at hw0_1 hw2
                · have hw1_2 : w 1 = 2 := by omega
                  have hw_eq : w = ![1, 2, 2] :=
                    funext fun i ↦ by fin_cases i <;> simp [hw0_1, hw1_2, hw2]
                  have hQ := nonSimplicialInv546_mem (hw_eq ▸ hw)
                  simp [nonSimplicialInv546, nonSimplicialDeg] at hQ
          all_goals
            by_cases hw_gt : w 2 < w 1
            · rcases nonSimplicial_y_gt_z hw hw_gt (by simp at hzw; omega) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hzw hdw ⊢
            · simp at hdw; omega
        · exact Or.inr (Or.inr (by simp; omega))
      by_cases ha3 : a 2 + 3 ≤ a 1; · exact hstepR a b ha hb hz hdiff hRa ha3
      by_cases hb3 : b 2 + 3 ≤ b 1
      · have hcomm : a + b = b + a := add_comm a b
        rw [hcomm]; exact hstepR b a hb ha (hcomm ▸ hz) (hcomm ▸ hdiff) hRb hb3
      simp only [Fin.isValue, Pi.add_apply] at hz hdiff
      have ha_z2 : 2 ≤ a 2 := by
        by_contra hlt; rcases nonSimplicial_z_le_one ha (by omega) with rfl | rfl | rfl <;>
          simp at hz hdiff hb3 <;> omega
      have hb_z2 : 2 ≤ b 2 := by
        by_contra hlt; rcases nonSimplicial_z_le_one hb (by omega) with rfl | rfl | rfl <;>
          simp at hz hdiff ha3 <;> omega
      rcases nonSimplicial_y_gt_z ha (by omega) (by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases nonSimplicial_y_gt_z hb (by omega) (by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at hz hdiff ⊢) u hu
  intro hmem; rcases hinv _ hmem (by decide) (by decide) with h | h | h <;> simp at h

private lemma nonSimplicial_rayMultiplicity_eq (idx : Fin 4) :
    rayMultiplicity nonSimplicialExampleSemigroup (nonSimplicialRay idx) =
      match idx with | 0 => ![3, 0, 3] | 1 => ![0, 2, 2] | 2 => ![2, 4, 2] | 3 => ![2, 1, 1] := by
  let S := nonSimplicialExampleSemigroup
  have hfg := nonSimplicial_isCSemigroup.1
  have hm_S := rayMultiplicity_mem hfg (nonSimplicialRay idx)
  have hm_ne := rayMultiplicity_ne_zero hfg (nonSimplicialRay idx)
  obtain ⟨c, hc_mem, hceq⟩ := rayMultiplicity_mem_extremalRaySet hfg (nonSimplicialRay idx)
  obtain ⟨k, hk⟩ := (mem_nonSimplicialRayFace_iff idx c).mp hc_mem
  have hm_eq : rayMultiplicity S (nonSimplicialRay idx) = k • nonSimplicialRayGen idx :=
    hceq.symm.trans hk
  have hk_pos : 0 < k := by
    by_contra h0; rw [Nat.not_lt, Nat.le_zero] at h0; subst h0; exact hm_ne (by simpa using hm_eq)
  have hle_k : ∀ (j : Fin 4) (g : Fin 3 → ℕ) (m : ℕ), g = m • nonSimplicialRayGen j →
      g ∈ S → g ≠ 0 → (∃ c : Fin 3, (nonSimplicialRayGen j) c = 1 ∧ g c = m) →
      rayMultiplicity S (nonSimplicialRay j) = k • nonSimplicialRayGen j → k ≤ m := by
    intro j g m hgm hgS hg0 ⟨coord, hc1, hcm⟩ hmeq
    have hle := rayMultiplicity_le_of_mem hfg (nonSimplicialRay j)
      ⟨⟨g, (nonSimplicial_mem_cone_iff g).mpr (by
        rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;>
          simp [hgm, inNonSimplicialPyramid, nonSimplicialRayGen, Matrix.cons_val_two] <;> omega)⟩,
        (mem_nonSimplicialRayFace_iff j _).mpr ⟨m, hgm⟩, rfl⟩ hgS hg0 coord
    dsimp only at hle; rw [hmeq, Pi.smul_apply, smul_eq_mul, hc1, mul_one, hcm] at hle; exact hle
  have hgen : ∀ v ∈ ({![3, 0, 3], ![0, 2, 2], ![2, 4, 2], ![2, 1, 1]} : Set (Fin 3 → ℕ)),
      v ∈ S := fun _ hv ↦ AddSubmonoid.subset_closure (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl <;> simp)
  have hnot1 : ∀ j : Fin 4, j ≠ 3 →
      rayMultiplicity S (nonSimplicialRay j) = k • nonSimplicialRayGen j →
      rayMultiplicity S (nonSimplicialRay j) ∈ S → k ≠ 1 := by
    intro j hj3 hmeq hm_j rfl; rw [hmeq, one_smul] at hm_j
    rcases nonSimplicial_z_le_one hm_j (by fin_cases j <;> decide) with h | h | h <;>
      fin_cases j <;> simp_all [nonSimplicialRayGen]
  fin_cases idx
  · have := hle_k 0 _ 3 (by decide) (hgen ![3, 0, 3] (by simp)) (by decide) ⟨0, rfl, rfl⟩ hm_eq
    have hne1 := hnot1 0 (by decide) hm_eq hm_S; rw [hm_eq] at hm_S
    have hk_ge : 3 ≤ k := by
      by_contra hlt
      rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
      · omega
      · exact absurd rfl hne1
      · obtain rfl : k = 2 := by omega
        have h0 := (nonSimplicial_y_le_two hm_S).1 (by simp [nonSimplicialRayGen])
        simp [nonSimplicialRayGen] at h0
    obtain rfl : k = 3 := (by omega); rw [hm_eq]; decide
  · have := hle_k 1 _ 2 (by decide) (hgen ![0, 2, 2] (by simp)) (by decide) ⟨1, rfl, rfl⟩ hm_eq
    have hne1 := hnot1 1 (by decide) hm_eq hm_S
    obtain rfl : k = 2 := (by omega); rw [hm_eq]; decide
  · have := hle_k 2 _ 2 (by decide) (hgen ![2, 4, 2] (by simp)) (by decide) ⟨0, rfl, rfl⟩ hm_eq
    have hne1 := hnot1 2 (by decide) hm_eq hm_S
    obtain rfl : k = 2 := (by omega); rw [hm_eq]; decide
  · have := hle_k 3 _ 1 (by decide) (hgen ![2, 1, 1] (by simp)) (by decide) ⟨1, rfl, rfl⟩ hm_eq
    obtain rfl : k = 1 := (by omega); rw [hm_eq]; decide

/-- **Counterexample 2 to Algorithm 4 (omitting simpliciality from `\KwIn`)**:
On `S = nonSimplicialExampleSemigroup \le (\mathrm{Fin}\ 3 \to \mathbb{N})`, `S` has `4 > 3`
extremal rays (`\neg \mathrm{IsSimplicial}\ S` and `\neg \mathrm{IsLinearlyIndependentRays}\ S`).
Even with `0 \in \mathcal{A}`, for `x = (7, 8, 8) \in S \setminus \mathcal{A}` and
`e = ((3,0,3), (0,2,2), (2,4,2), (2,1,1))`, `sequentialGreedyBound S e x = (1, 0, 1, 0)`, whose
search box `[0, 1] \times \{0\} \times [0, 1] \times \{0\}` misses `x - \mathcal{A}`. -/
theorem algorithm4_nonSimplicial_counterexample :
    let S := nonSimplicialExampleSemigroup
    IsCSemigroup S ∧ Nat.card (ExtremalRay S) = 4 ∧
      ¬ IsSimplicial S ∧ ¬ IsLinearlyIndependentRays S ∧
      (![7, 8, 8] : Fin 3 → ℕ) ∈ S ∧
      (![7, 8, 8] : Fin 3 → ℕ) ∉ (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) ∧
      ∃ e : Fin 4 ≃ ExtremalRay S, sequentialGreedyBound S e ![7, 8, 8] = ![1, 0, 1, 0] ∧
        ∀ (coeff : Fin 4 → ℕ) (a : Fin 3 → ℕ),
          (∀ i : Fin 4, coeff i ≤ sequentialGreedyBound S e ![7, 8, 8] i) →
          a ∈ (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) →
          (∑ i : Fin 4, coeff i • rayMultiplicity S (e i)) + a ≠ ![7, 8, 8] := by
  intro S; have hcs := nonSimplicial_isCSemigroup; have hfg := hcs.1
  let _ : Finite (ExtremalRay S) := finite_extremalRay hfg
  let _ : Fintype (ExtremalRay S) := Fintype.ofFinite (ExtremalRay S); classical
  have hcard4 : Nat.card (ExtremalRay S) = 4 :=
    (Nat.card_eq_fintype_card (α := ExtremalRay S)).trans
      (Fintype.card_eq.mpr ⟨nonSimplicialRayEquiv.symm⟩)
  have hnot_simp : ¬ IsSimplicial S := by rw [isSimplicial_def, hcard4]; omega
  have hnot_lin : ¬ IsLinearlyIndependentRays S := by
    rw [isLinearlyIndependentRays_def, Fintype.not_linearIndependent_iff]
    let c : ExtremalRay S → ℚ := fun τ ↦ if τ = nonSimplicialRay 0 then 2
      else if τ = nonSimplicialRay 1 then -3 else if τ = nonSimplicialRay 2 then 3 else -6
    refine ⟨c, ?_, nonSimplicialRay 0, by simp [c]⟩
    rw [(Equiv.sum_comp nonSimplicialRayEquiv _).symm, Fin.sum_univ_four]
    have hne : ∀ i j : Fin 4, i ≠ j → nonSimplicialRay i ≠ nonSimplicialRay j :=
      fun _ _ hij ↦ nonSimplicialRay_injective.ne hij
    change ((c (nonSimplicialRay 0) • toRatVec 3 (rayMultiplicity S (nonSimplicialRay 0)) +
      c (nonSimplicialRay 1) • toRatVec 3 (rayMultiplicity S (nonSimplicialRay 1))) +
        c (nonSimplicialRay 2) • toRatVec 3 (rayMultiplicity S (nonSimplicialRay 2))) +
          c (nonSimplicialRay 3) • toRatVec 3 (rayMultiplicity S (nonSimplicialRay 3)) = 0
    dsimp only [S, c]; simp only [hne 1 0 (by decide), hne 2 0 (by decide), hne 2 1 (by decide),
      hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide), ↓reduceIte]
    ext j; fin_cases j <;> simp [nonSimplicial_rayMultiplicity_eq] <;> norm_num
  have hgenS : ∀ v ∈ ({![3, 0, 3], ![4, 0, 4], ![5, 0, 5], ![0, 2, 2], ![0, 3, 3], ![2, 4, 2],
      ![3, 6, 3], ![2, 1, 1], ![1, 1, 1], ![3, 3, 2], ![2, 2, 3], ![3, 1, 4], ![1, 2, 3],
      ![1, 4, 3], ![1, 5, 4], ![4, 9, 5], ![5, 11, 6], ![5, 1, 4], ![6, 1, 5], ![9, 4, 5],
      ![11, 5, 6]} : Set (Fin 3 → ℕ)), v ∈ S := fun _ hv ↦ AddSubmonoid.subset_closure hv
  have h766_mem : (![7, 6, 6] : Fin 3 → ℕ) ∈ S :=
    (show (![7, 6, 6] : Fin 3 → ℕ) = ![0, 2, 2] + ![2, 1, 1] + ![2, 1, 1] + ![2, 1, 1] + ![1, 1, 1]
      by decide) ▸ S.add_mem (S.add_mem (S.add_mem (S.add_mem (hgenS _ (by simp))
      (hgenS _ (by simp))) (hgenS _ (by simp))) (hgenS _ (by simp))) (hgenS _ (by simp))
  have hx_mem : (![7, 8, 8] : Fin 3 → ℕ) ∈ S :=
    (show (![7, 8, 8] : Fin 3 → ℕ) = ![0, 2, 2] + ![7, 6, 6] by decide) ▸
      S.add_mem (hgenS _ (by simp)) h766_mem
  have hx_not_ap : (![7, 8, 8] : Fin 3 → ℕ) ∉
      (⋂ τ : ExtremalRay S, aperySet S (rayMultiplicity S τ)) := fun hall ↦ by
    have h1 := (Set.mem_iInter.mp hall (nonSimplicialRay 1)).2
    rw [nonSimplicial_rayMultiplicity_eq] at h1; exact h1 ⟨![7, 6, 6], h766_mem, by decide⟩
  have hbound_le : ∀ (x : Fin 3 → ℕ) (idx : Fin 4) (b : ℕ), inNonSimplicialPyramid x →
      (∀ c : Fin 3 → ℕ, inNonSimplicialPyramid c →
        (b + 1) • rayMultiplicity S (nonSimplicialRay idx) + c ≠ x) →
      greedyRayBound S x (nonSimplicialRay idx) ≤ b := by
    intro x idx b hxp hno; by_contra hgt; push Not at hgt
    obtain ⟨⟨c, hc, hceq⟩, _⟩ := greedyRayBound_spec hfg ((nonSimplicial_mem_cone_iff x).mpr hxp)
      (nonSimplicialRay idx)
    exact hno _ ((nonSimplicial_mem_cone_iff _).mp ((coneOfSet _).add_mem ((coneOfSet _).nsmul_mem
      (subset_coneOfSet _ (rayMultiplicity_mem hfg (nonSimplicialRay idx))) _) hc))
      (by rw [← add_assoc, ← add_nsmul, Nat.add_sub_of_le hgt, hceq])
  have hbound_ge1 : ∀ (x rem : Fin 3 → ℕ) (idx : Fin 4), inNonSimplicialPyramid x →
      inNonSimplicialPyramid rem → rayMultiplicity S (nonSimplicialRay idx) + rem = x →
      1 ≤ greedyRayBound S x (nonSimplicialRay idx) := fun x rem idx hxp hremp hadd ↦
    (greedyRayBound_spec hfg ((nonSimplicial_mem_cone_iff x).mpr hxp) (nonSimplicialRay idx)).2 1
      ⟨rem, (nonSimplicial_mem_cone_iff rem).mpr hremp, by simpa using hadd⟩
  have hceq_xyz : ∀ (idx : Fin 4) (c x : Fin 3 → ℕ) (m : ℕ),
      m • rayMultiplicity S (nonSimplicialRay idx) + c = x →
      c 0 + m * (match idx with | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 2) = x 0 ∧
      c 1 + m * (match idx with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1) = x 1 ∧
      c 2 + m * (match idx with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 1) = x 2 := by
    intro idx c x m hceq; dsimp only [S] at hceq; rw [nonSimplicial_rayMultiplicity_eq] at hceq
    have h0 := congrFun hceq 0; have h1 := congrFun hceq 1; have h2 := congrFun hceq 2
    fin_cases idx <;> simp at h0 h1 h2 ⊢ <;> omega
  have hpyr0 : inNonSimplicialPyramid ![7, 8, 8] := by simp [inNonSimplicialPyramid]
  have hpyr1 : inNonSimplicialPyramid ![4, 8, 5] := by simp [inNonSimplicialPyramid]
  have hpyr2 : inNonSimplicialPyramid ![2, 4, 3] := by simp [inNonSimplicialPyramid]
  have hrm0 : rayMultiplicity S (nonSimplicialRay 0) + ![4, 8, 5] = ![7, 8, 8] := by
    dsimp only [S]; rw [nonSimplicial_rayMultiplicity_eq]; decide
  have hrm2 : rayMultiplicity S (nonSimplicialRay 2) + ![2, 4, 3] = ![4, 8, 5] := by
    dsimp only [S]; rw [nonSimplicial_rayMultiplicity_eq]; decide
  have hb0 := le_antisymm (hbound_le ![7, 8, 8] 0 1 hpyr0 fun c ⟨_, p2, _, _⟩ hceq ↦ by
      have := hceq_xyz 0 c ![7, 8, 8] 2 hceq; simp at this; omega)
    (hbound_ge1 ![7, 8, 8] ![4, 8, 5] 0 hpyr0 hpyr1 hrm0)
  have hb1 := Nat.le_zero.mp (hbound_le ![4, 8, 5] 1 0 hpyr1 fun c ⟨_, _, p3, _⟩ hceq ↦ by
    have := hceq_xyz 1 c ![4, 8, 5] 1 hceq; simp at this; omega)
  have hb2 := le_antisymm (hbound_le ![4, 8, 5] 2 1 hpyr1 fun c ⟨p1, _, _, _⟩ hceq ↦ by
      have := hceq_xyz 2 c ![4, 8, 5] 2 hceq; simp at this; omega)
    (hbound_ge1 ![4, 8, 5] ![2, 4, 3] 2 hpyr1 hpyr2 hrm2)
  have hb3 := Nat.le_zero.mp (hbound_le ![2, 4, 3] 3 0 hpyr2 fun c ⟨_, p2, _, _⟩ hceq ↦ by
    have := hceq_xyz 3 c ![2, 4, 3] 1 hceq; simp at this; omega)
  have hgreedy_eq : sequentialGreedyBound S nonSimplicialRayEquiv ![7, 8, 8] = ![1, 0, 1, 0] := by
    have hstep_aux : ∀ (n : ℕ) (hn : n < 4) (x y : Fin 3 → ℕ) (v : Fin 4 → ℕ) (b : ℕ),
        greedyRayBound S x (nonSimplicialRay ⟨n, hn⟩) = b →
        x - b • (match (⟨n, hn⟩ : Fin 4) with
          | 0 => ![3, 0, 3] | 1 => ![0, 2, 2] | 2 => ![2, 4, 2] | 3 => ![2, 1, 1]) = y →
        sequentialGreedyAux S nonSimplicialRayEquiv ![7, 8, 8] n = (x, v) →
        sequentialGreedyAux S nonSimplicialRayEquiv ![7, 8, 8] (n + 1) =
          (y, Function.update v ⟨n, hn⟩ b) := by
      intro n hn x y v b hb hsub hprev; rw [sequentialGreedyAux_succ, hprev]
      dsimp only; simp only [hn, dite_true]
      have heq : nonSimplicialRayEquiv ⟨n, hn⟩ = nonSimplicialRay ⟨n, hn⟩ := rfl
      rw [heq, hb, nonSimplicial_rayMultiplicity_eq, hsub]
    have hst4 := hstep_aux 3 (by decide) ![2, 4, 3] ![2, 4, 3] _ 0 hb3 (by decide)
      (hstep_aux 2 (by decide) ![4, 8, 5] ![2, 4, 3] _ 1 hb2 (by decide)
        (hstep_aux 1 (by decide) ![4, 8, 5] ![4, 8, 5] _ 0 hb1 (by decide)
          (hstep_aux 0 (by decide) ![7, 8, 8] ![4, 8, 5] 0 1 hb0 (by decide) rfl)))
    rw [sequentialGreedyBound_def, hst4]; ext i; fin_cases i <;> decide
  refine ⟨hcs, hcard4, hnot_simp, hnot_lin, hx_mem, hx_not_ap,
    nonSimplicialRayEquiv, hgreedy_eq, ?_⟩
  intro coeff a hcoeff ha hsum; rw [hgreedy_eq] at hcoeff
  have hc0 : coeff 0 ≤ 1 := hcoeff 0; have hc1 : coeff 1 = 0 := Nat.le_zero.mp (hcoeff 1)
  have hc2 : coeff 2 ≤ 1 := hcoeff 2; have hc3 : coeff 3 = 0 := Nat.le_zero.mp (hcoeff 3)
  rw [Fin.sum_univ_four] at hsum; set c0 := coeff 0; set c2 := coeff 2
  change ((c0 • rayMultiplicity S (nonSimplicialRay 0) +
    coeff 1 • rayMultiplicity S (nonSimplicialRay 1)) +
      c2 • rayMultiplicity S (nonSimplicialRay 2)) +
        coeff 3 • rayMultiplicity S (nonSimplicialRay 3) + a = ![7, 8, 8] at hsum
  rw [hc1, hc3] at hsum; simp only [zero_smul, add_zero] at hsum
  dsimp only [S] at hsum; repeat rw [nonSimplicial_rayMultiplicity_eq] at hsum
  have h0s := congrFun hsum 0; have h1s := congrFun hsum 1; have h2s := congrFun hsum 2
  simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, mul_zero, mul_two, Nat.zero_add] at h0s h1s h2s
  norm_num at h0s h1s h2s; have ha0 := (Set.mem_iInter.mp ha (nonSimplicialRay 0)).1
  have hvec3 : ∀ (u : Fin 3 → ℕ) (x y z : ℕ), u 0 = x → u 1 = y → u 2 = z → u = ![x, y, z] :=
    fun u x y z p0 p1 p2 ↦ by ext i; fin_cases i <;> simp [p0, p1, p2]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0 with hc0' | hc0' <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc2 with hc2' | hc2' <;>
    (rw [hc0'] at hsum h0s h2s; rw [hc2'] at hsum h0s h1s h2s)
  · simp only [zero_smul, zero_add] at hsum; subst hsum; exact hx_not_ap ha
  · exact nonSimplicial_notMem_546 (hvec3 a 5 4 6 (by omega) (by omega) (by omega) ▸ ha0)
  · exact nonSimplicial_notMem_485 (hvec3 a 4 8 5 (by omega) (by omega) (by omega) ▸ ha0)
  · rcases nonSimplicial_y_gt_z (hvec3 a 2 4 3 (by omega) (by omega) (by omega) ▸ ha0)
      (by decide) (by decide) with h | h | h | h | h | h | h | h <;>
      have h0 := congrFun h 0 <;> have h2 := congrFun h 2 <;> simp at h0 h2
end Counterexamples
end Papers.arxiv_2405_14648
