module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Won Cho, Nik Ruskuc, "On Finite
   Presentability of Subsemigroups of the Monogenic Free Inverse Semigroup", arXiv:2404.05244,
   https://arxiv.org/abs/2404.05244. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Schein
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.Ring

/-!
# Infinitely Many Idempotents and Non-Finite Presentability in $FI_1$

This module formalizes the forward direction of the characterization of finitely presented
subsemigroups of the monogenic free inverse semigroup $FI_1$
(`InverseSemigroup.MonogenicFreeInverse`):

1. **Infinite idempotents (`infinite_idempotents_tfae`)**: for $S = \langle A \rangle \le FI_1$ with
   $A$ finite, containing infinitely many idempotents is equivalent to containing both a positive
   and a negative element in $S$ (or in $A$).
2. **Balanced pairs and grid idempotents (`gridIdem`, `gridIdemOrderIso`,
   `exists_incomparable_gridIdem_gt`)**: opposite-displacement elements $u_1, u_2 \in S$ generate a
   two-parameter idempotent grid order-isomorphic to
   $(\mathbb{N}_0 \times \mathbb{N}_0 \setminus \{(0, 0)\})^{\mathrm{op}}$, meeting infinitely many
   $\mathcal{D}$-classes and admitting incomparable grid idempotents above any level.
3. **Truncated homomorphism $\psi_n$ and section map $\sigma_n$
   (`scheinGeneratedSubsemigroup`, `lift_scheinPsi_eq_of_lift_genEval_eq`, `scheinSigma`)**:
   using Schein's partial transformations $\alpha_n, \beta_n$ on $\{0, \dots, n\}$ and
   ideal-complement presentation restriction, $\psi_n$ factors coherently on $C_n$, $\sigma_m$ is
   locally multiplicative on $C_n$ ($m \ge 3n$), and $\sigma_m(e), \sigma_m(f)$ fail to commute on
   incomparable idempotents $e \in C_n$, $f \in D_m$.
4. **Non-finite presentability (`not_isFinitelyPresented_of_fg_of_infinite_idempotents`,
   `not_isFinitelyPresented_of_fg_of_infinite_subtype_idempotents`)**: no finitely generated
   subsemigroup of $FI_1$ with infinitely many idempotents is finitely presented as a semigroup.

## Main declarations

- `InverseSemigroup.MonogenicFreeInverse.infinite_idempotents_tfae`,
  `InverseSemigroup.MonogenicFreeInverse.infinite_idempotents_iff_pos_and_neg_mem`,
  `InverseSemigroup.MonogenicFreeInverse.finite_idempotents_iff_forall_nonneg_or_forall_nonpos`.
- `InverseSemigroup.MonogenicFreeInverse.exists_balanced_pos_neg_of_infinite_idempotents`,
  `InverseSemigroup.MonogenicFreeInverse.gridIdem`,
  `InverseSemigroup.MonogenicFreeInverse.gridIdemSet`,
  `InverseSemigroup.MonogenicFreeInverse.gridIdemOrderIso`,
  `InverseSemigroup.MonogenicFreeInverse.infinite_dClass_inter_closure_pair`,
  `InverseSemigroup.MonogenicFreeInverse.exists_incomparable_gridIdem_gt`.
- `InverseSemigroup.MonogenicFreeInverse.scheinGeneratedSubsemigroup`,
  `InverseSemigroup.MonogenicFreeInverse.lift_scheinPsi_eq_of_lift_genEval_eq`,
  `InverseSemigroup.MonogenicFreeInverse.scheinSigma`,
  `InverseSemigroup.MonogenicFreeInverse.scheinSigma_congr_of_mem_cSet`,
  `InverseSemigroup.MonogenicFreeInverse.scheinSigma_mul_of_mem_cSet`,
  `InverseSemigroup.MonogenicFreeInverse.scheinSigma_mul_ne_comm_of_incomparable`.
- `InverseSemigroup.MonogenicFreeInverse.not_isFinitelyPresented_of_fg_of_infinite_idempotents`,
  `not_isFinitelyPresented_of_fg_of_infinite_subtype_idempotents`.

## Source correspondence

- `main.tex` (`arXiv:2404.05244v2`, Jung Won Cho and Nik Ruškuc,
  *On Finite Presentability of Subsemigroups of the Monogenic Free Inverse Semigroup*):
  - Theorem 1 (`\label{thm:Schein}`): re-exported from
    `PaperLib.GroupTheory.FinitelyPresentedSemigroup.Schein`
    (`not_isFinitelyPresented_monogenicFreeInverse`,
    `not_isFinitelyPresented_freeInverseSemigroup_unit`).
  - Section 3 (`\label{sec:forward}`), Proposition 3.1 (`\label{prop:forward}`):
    `not_isFinitelyPresented_of_fg_of_infinite_idempotents`,
    `not_isFinitelyPresented_of_fg_of_infinite_subtype_idempotents`.
  - Lemma 3.2 (`\label{lem:useful}`): `infinite_idempotents_tfae`,
    `infinite_idempotents_iff_pos_and_neg_mem`,
    `finite_idempotents_iff_forall_nonneg_or_forall_nonpos`.
  - Remark 3.3 (`\label{rm:fig}`): `\label{rm_fig_1}`
    (`exists_balanced_pos_neg_of_infinite_idempotents`), `\label{rm_fig_2}` (`gridIdem`,
    `gridIdem_mem_closure`, `isIdempotentElem_gridIdem`, `coe_gridIdem_a`, `coe_gridIdem_b`,
    `gridIdemSet`, `gridIdemOrderIso`, `infinite_dClass_inter_closure_pair`), `\label{rm_fig_3}`
    (`exists_incomparable_gridIdem_gt`).
  - Lemma 3.4 (`\label{lem:schein}`): re-exported from
    `PaperLib.GroupTheory.FinitelyPresentedSemigroup.Schein` (`scheinAlpha`, `scheinBeta`,
    `scheinAlpha_mul_scheinBeta_mul_scheinAlpha`, `scheinBeta_mul_scheinAlpha_mul_scheinBeta`,
    `scheinBeta_pow_comm_of_gt_or_add_le`, `scheinBeta_pow_ne_comm_of_add_gt`).
  - Lemma 3.5 (`\label{lem:ideal}`): re-exported from
    `PaperLib.GroupTheory.FinitelyPresentedSemigroup.Basic`
    (`Semigroup.IsDefinedByPresentation.exists_idealComplIncl_and_lift_eq`).
  - Lemma 3.6 (`\label{la:special}`): `scheinGeneratedSubsemigroup`,
    `lift_scheinPsi_eq_of_lift_genEval_eq`.
  - Lemma 3.7 (`\label{la:new_cor}`): `scheinSigma`,
    `scheinSigma_mul_of_mem_cSet` (`\label{new_cor_1}`),
    `scheinSigma_mul_ne_comm_of_incomparable` (`\label{new_cor_2}`).
-/

@[expose] public section

namespace Papers.arxiv_2404_05244

open _root_.InverseSemigroup
open _root_.InverseSemigroup.MonogenicFreeInverse

/-! ### 1. Characterization of Subsemigroups with Infinitely Many Idempotents -/

namespace InverseSemigroup.MonogenicFreeInverse

private lemma ppow_mem_subsemigroup {M : Type*} [Semigroup M] (S : Subsemigroup M) {u : M}
    (hu : u ∈ S) (k : ℕ+) : Semigroup.ppow u k ∈ S := by
  induction k using PNat.recOn with
  | one => simpa only [Semigroup.ppow_one] using hu
  | succ _ ih => rw [Semigroup.ppow_succ]; exact S.mul_mem ih hu

private lemma coe_toPNat_nat (n : ℕ) (h : 0 < n) : (n.toPNat h : ℕ) = n := rfl

private lemma rightBlock_coords {u₁ u₂ : MonogenicFreeInverse} {n₁ n₂ : ℕ+}
    (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0) (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) (k : ℕ+) :
    let r := Semigroup.ppow u₁ (n₁ * k) * Semigroup.ppow u₂ (n₂ * k)
    (r.a : ℤ) = max (u₁.a : ℤ) ((u₂.a : ℤ) + u₂.p) ∧ r.p = 0 ∧
      (r.b : ℤ) = (k : ℕ) * ((n₁ : ℕ) * u₁.p) + max ((u₁.b : ℤ) - u₁.p) (u₂.b : ℤ) := by
  intro r
  have hp_eq : ((n₁ * k : ℕ+) : ℕ) * u₁.p = (k : ℕ) * ((n₁ : ℕ) * u₁.p) := by
    rw [PNat.mul_coe]; push_cast; ring
  have hq_eq : ((n₂ * k : ℕ+) : ℕ) * (-u₂.p) = (k : ℕ) * ((n₁ : ℕ) * u₁.p) := by
    rw [PNat.mul_coe]; push_cast
    calc ((n₂ : ℕ) : ℤ) * (k : ℕ) * (-u₂.p) = (k : ℕ) * (((n₂ : ℕ) : ℤ) * (-u₂.p)) := by ring
      _ = (k : ℕ) * (((n₁ : ℕ) : ℤ) * u₁.p) := by rw [hbal]
  have hneg : ((n₂ * k : ℕ+) : ℕ) * u₂.p = -((k : ℕ) * ((n₁ : ℕ) * u₁.p)) := by rw [← hq_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [r]
    rw [coe_mul_a, ppow_a_of_p_pos hp₁, coe_ppow_a_of_p_neg hp₂, ppow_p, hp_eq, hq_eq]; omega
  · dsimp only [r]; rw [mul_p, ppow_p, ppow_p, hp_eq, hneg, add_neg_cancel]
  · dsimp only [r]
    rw [coe_mul_b, coe_ppow_b_of_p_pos hp₁, ppow_b_of_p_neg hp₂, ppow_p, hp_eq]; omega

private lemma infinite_idempotents_of_pos_and_neg {S : Subsemigroup MonogenicFreeInverse}
    (hpos : ∃ x ∈ S, IsPositiveElem x) (hneg : ∃ y ∈ S, IsNegativeElem y) :
    {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Infinite := by
  rcases hpos with ⟨u₁, hu₁S, hp₁⟩; rcases hneg with ⟨u₂, hu₂S, hp₂⟩
  rw [isPositiveElem_iff] at hp₁; rw [isNegativeElem_iff] at hp₂
  let n₁ : ℕ+ := (-u₂.p).toNat.toPNat (by omega)
  let n₂ : ℕ+ := u₁.p.toNat.toPNat (by omega)
  have hbal : ((n₁ : ℕ) : ℤ) * u₁.p = ((n₂ : ℕ) : ℤ) * (-u₂.p) := by
    change ((-u₂.p).toNat : ℤ) * u₁.p = (u₁.p.toNat : ℤ) * (-u₂.p)
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), mul_comm]
  have hm_pos : 0 < ((n₁ : ℕ) : ℤ) * u₁.p := mul_pos (Nat.cast_pos.mpr n₁.pos) hp₁
  let f : ℕ+ → MonogenicFreeInverse := fun k ↦
    Semigroup.ppow u₁ (n₁ * k) * Semigroup.ppow u₂ (n₂ * k)
  have hf_mem : ∀ k : ℕ+, f k ∈ {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e} :=
    fun k ↦ ⟨S.mul_mem (ppow_mem_subsemigroup S hu₁S _) (ppow_mem_subsemigroup S hu₂S _),
      isIdempotentElem_iff_p_eq_zero.mpr (rightBlock_coords hp₁ hp₂ hbal k).2.1⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have hb := congrArg (fun z : MonogenicFreeInverse ↦ (z.b : ℤ)) hk
    rw [(rightBlock_coords hp₁ hp₂ hbal k₁).2.2, (rightBlock_coords hp₁ hp₂ hbal k₂).2.2] at hb
    have hmul_eq : ((k₁ : ℕ) : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) =
        ((k₂ : ℕ) : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) := by omega
    exact PNat.eq (Int.ofNat.inj (mul_right_cancel₀ (ne_of_gt hm_pos) hmul_eq))
  exact (Set.infinite_range_of_injective hf_inj).mono (Set.range_subset_iff.mpr hf_mem)

private lemma finite_closure_of_forall_p_eq_zero {A₀ : Set MonogenicFreeInverse}
    (hA₀ : A₀.Finite) (hp : ∀ x ∈ A₀, x.p = 0) :
    (Subsemigroup.closure A₀ : Set MonogenicFreeInverse).Finite := by
  classical
  let M : ℕ := hA₀.toFinset.sup fun x ↦ x.a + x.b
  have hbound : ∀ z ∈ Subsemigroup.closure A₀, z.p = 0 ∧ z.a ≤ M ∧ z.b ≤ M := fun z hz ↦ by
    induction hz using Subsemigroup.closure_induction with
    | mem x hx =>
      have hle := Finset.le_sup (f := fun y ↦ y.a + y.b) (hA₀.mem_toFinset.mpr hx)
      exact ⟨hp x hx, by omega, by omega⟩
    | mul u v _ _ ihu ihv =>
      rcases ihu with ⟨hup, hua, hub⟩; rcases ihv with ⟨hvp, hva, hvb⟩
      have ha : ((u * v).a : ℤ) ≤ (M : ℤ) := by rw [coe_mul_a, hup, sub_zero]; omega
      have hb : ((u * v).b : ℤ) ≤ (M : ℤ) := by rw [coe_mul_b, hup, add_zero]; omega
      exact ⟨by rw [mul_p, hup, hvp, add_zero], Int.ofNat_le.mp ha, Int.ofNat_le.mp hb⟩
  exact (finite_cSet (2 * M)).subset fun z hz ↦ by
    rcases hbound z hz with ⟨-, hza, hzb⟩; rw [mem_cSet_iff]; omega

private lemma finite_idempotents_closure_of_forall_nonneg {A : Set MonogenicFreeInverse}
    (hA : A.Finite) (hnonneg : ∀ x ∈ A, 0 ≤ x.p) :
    {e ∈ (Subsemigroup.closure A : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite := by
  let A₀ : Set MonogenicFreeInverse := {x ∈ A | x.p = 0}
  have hind : ∀ z ∈ Subsemigroup.closure A,
      0 ≤ z.p ∧ (z.p = 0 → z ∈ Subsemigroup.closure A₀) := fun z hz ↦ by
    induction hz using Subsemigroup.closure_induction with
    | mem x hx => exact ⟨hnonneg x hx, fun hxp ↦ Subsemigroup.subset_closure ⟨hx, hxp⟩⟩
    | mul u v _ _ ihu ihv =>
      refine ⟨by rw [mul_p]; exact _root_.add_nonneg ihu.1 ihv.1, fun hp0 ↦ ?_⟩
      rw [mul_p] at hp0
      exact (Subsemigroup.closure A₀).mul_mem
        (ihu.2 (by have := ihu.1; have := ihv.1; omega))
        (ihv.2 (by have := ihu.1; have := ihv.1; omega))
  exact (finite_closure_of_forall_p_eq_zero (hA.sep _) fun _ hx ↦ hx.2).subset fun z ⟨hz, hzI⟩ ↦
    (hind z hz).2 (isIdempotentElem_iff_p_eq_zero.mp hzI)

private lemma finite_idempotents_closure_of_forall_nonpos {A : Set MonogenicFreeInverse}
    (hA : A.Finite) (hnonpos : ∀ x ∈ A, x.p ≤ 0) :
    {e ∈ (Subsemigroup.closure A : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite := by
  let A₀ : Set MonogenicFreeInverse := {x ∈ A | x.p = 0}
  have hind : ∀ z ∈ Subsemigroup.closure A,
      z.p ≤ 0 ∧ (z.p = 0 → z ∈ Subsemigroup.closure A₀) := fun z hz ↦ by
    induction hz using Subsemigroup.closure_induction with
    | mem x hx => exact ⟨hnonpos x hx, fun hxp ↦ Subsemigroup.subset_closure ⟨hx, hxp⟩⟩
    | mul u v _ _ ihu ihv =>
      refine ⟨by rw [mul_p]; exact add_nonpos ihu.1 ihv.1, fun hp0 ↦ ?_⟩
      rw [mul_p] at hp0
      exact (Subsemigroup.closure A₀).mul_mem
        (ihu.2 (by have := ihu.1; have := ihv.1; omega))
        (ihv.2 (by have := ihu.1; have := ihv.1; omega))
  exact (finite_closure_of_forall_p_eq_zero (hA.sep _) fun _ hx ↦ hx.2).subset fun z ⟨hz, hzI⟩ ↦
    (hind z hz).2 (isIdempotentElem_iff_p_eq_zero.mp hzI)

/-- For a subsemigroup `S` of `MonogenicFreeInverse` generated by a finite subset `A`, containing
infinitely many idempotents is equivalent to containing both a positive and a negative element in
`S`, and to containing both a positive and a negative element in `A`. -/
theorem infinite_idempotents_tfae {S : Subsemigroup MonogenicFreeInverse}
    {A : Set MonogenicFreeInverse} (hA : A.Finite) (hgen : Subsemigroup.closure A = S) :
    List.TFAE
      [ {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Infinite,
        (∃ x ∈ S, IsPositiveElem x) ∧ (∃ y ∈ S, IsNegativeElem y),
        (∃ x ∈ A, IsPositiveElem x) ∧ (∃ y ∈ A, IsNegativeElem y) ] := by
  tfae_have 1 → 3 := fun hInf ↦ by
    by_contra hnot; rw [not_and_or] at hnot; subst hgen
    rcases hnot with hno_pos | hno_neg
    · exact hInf (finite_idempotents_closure_of_forall_nonpos hA fun x hx ↦
        not_lt.mp fun hpos ↦ hno_pos ⟨x, hx, hpos⟩)
    · exact hInf (finite_idempotents_closure_of_forall_nonneg hA fun x hx ↦
        not_lt.mp fun hneg ↦ hno_neg ⟨x, hx, hneg⟩)
  tfae_have 3 → 2 := fun ⟨⟨x, hxA, hxP⟩, ⟨y, hyA, hyN⟩⟩ ↦
    ⟨⟨x, hgen ▸ Subsemigroup.subset_closure hxA, hxP⟩,
     ⟨y, hgen ▸ Subsemigroup.subset_closure hyA, hyN⟩⟩
  tfae_have 2 → 1 := fun ⟨hpos, hneg⟩ ↦ infinite_idempotents_of_pos_and_neg hpos hneg
  tfae_finish

/-- A finitely generated subsemigroup `S` of `MonogenicFreeInverse` contains infinitely many
idempotents if and only if it contains both a positive element and a negative element. -/
theorem infinite_idempotents_iff_pos_and_neg_mem
    {S : Subsemigroup MonogenicFreeInverse} (hFG : S.FG) :
    {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Infinite ↔
      (∃ x ∈ S, IsPositiveElem x) ∧ (∃ y ∈ S, IsNegativeElem y) := by
  obtain ⟨A, hgen, hA⟩ := Subsemigroup.fg_iff.mp hFG
  exact infinite_idempotents_tfae hA hgen _ (by simp) _ (by simp)

/-- A finitely generated subsemigroup `S` of `MonogenicFreeInverse` contains only finitely many
idempotents iff either `∀ x ∈ S, 0 ≤ x.p` or `∀ x ∈ S, x.p ≤ 0`. -/
theorem finite_idempotents_iff_forall_nonneg_or_forall_nonpos
    {S : Subsemigroup MonogenicFreeInverse} (hFG : S.FG) :
    {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Finite ↔
      (∀ x ∈ S, 0 ≤ x.p) ∨ (∀ x ∈ S, x.p ≤ 0) := by
  rw [← Set.not_infinite, infinite_idempotents_iff_pos_and_neg_mem hFG, not_and_or, Or.comm]
  simp only [isPositiveElem_iff, isNegativeElem_iff, not_exists, not_and, not_lt]

/-! ### 2. Balanced Opposite-Sign Pairs and the Two-Parameter Idempotent Grid -/

/-- Every finitely generated subsemigroup `S` of `MonogenicFreeInverse` with infinitely many
idempotents contains elements `u₁, u₂ ∈ S` with `u₁.p = p` and `u₂.p = -p` (`0 < p`). -/
theorem exists_balanced_pos_neg_of_infinite_idempotents
    {S : Subsemigroup MonogenicFreeInverse} (hFG : S.FG)
    (hInf : {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Infinite) :
    ∃ u₁ ∈ S, ∃ u₂ ∈ S, ∃ p : ℤ, 0 < p ∧ u₁.p = p ∧ u₂.p = -p := by
  rcases (infinite_idempotents_iff_pos_and_neg_mem hFG).mp hInf with
    ⟨⟨x, hxS, hxP⟩, ⟨y, hyS, hyN⟩⟩
  rw [isPositiveElem_iff] at hxP; rw [isNegativeElem_iff] at hyN
  let n₁ : ℕ+ := (-y.p).toNat.toPNat (by omega)
  let n₂ : ℕ+ := x.p.toNat.toPNat (by omega)
  refine ⟨Semigroup.ppow x n₁, ppow_mem_subsemigroup S hxS n₁,
    Semigroup.ppow y n₂, ppow_mem_subsemigroup S hyS n₂, ((n₁ : ℕ) : ℤ) * x.p,
    mul_pos (Nat.cast_pos.mpr n₁.pos) hxP, ppow_p x n₁, ?_⟩
  rw [ppow_p]; change (x.p.toNat : ℤ) * y.p = -(((-y.p).toNat : ℤ) * x.p)
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring

/-- The two-parameter element $u_1^{n_1 x} u_2^{n_2 x} u_2^{n_2 y} u_1^{n_1 y}$ in
`MonogenicFreeInverse` for `x, y : ℕ` with `0 < x + y`. -/
def gridIdem (u₁ u₂ : MonogenicFreeInverse) (n₁ n₂ : ℕ+)
    (x y : ℕ) (hxy : 0 < x + y) : MonogenicFreeInverse :=
  if hx : x = 0 then
    Semigroup.ppow u₂ (n₂ * y.toPNat (by omega)) * Semigroup.ppow u₁ (n₁ * y.toPNat (by omega))
  else if hy : y = 0 then
    Semigroup.ppow u₁ (n₁ * x.toPNat (Nat.pos_of_ne_zero hx)) *
      Semigroup.ppow u₂ (n₂ * x.toPNat (Nat.pos_of_ne_zero hx))
  else
    (Semigroup.ppow u₁ (n₁ * x.toPNat (Nat.pos_of_ne_zero hx)) *
      Semigroup.ppow u₂ (n₂ * x.toPNat (Nat.pos_of_ne_zero hx))) *
      (Semigroup.ppow u₂ (n₂ * y.toPNat (Nat.pos_of_ne_zero hy)) *
        Semigroup.ppow u₁ (n₁ * y.toPNat (Nat.pos_of_ne_zero hy)))

lemma gridIdem_def (u₁ u₂ : MonogenicFreeInverse) (n₁ n₂ : ℕ+) (x y : ℕ) (hxy : 0 < x + y) :
    gridIdem u₁ u₂ n₁ n₂ x y hxy =
      if hx : x = 0 then
        Semigroup.ppow u₂ (n₂ * y.toPNat (by omega)) * Semigroup.ppow u₁ (n₁ * y.toPNat (by omega))
      else if hy : y = 0 then
        Semigroup.ppow u₁ (n₁ * x.toPNat (Nat.pos_of_ne_zero hx)) *
          Semigroup.ppow u₂ (n₂ * x.toPNat (Nat.pos_of_ne_zero hx))
      else
        (Semigroup.ppow u₁ (n₁ * x.toPNat (Nat.pos_of_ne_zero hx)) *
          Semigroup.ppow u₂ (n₂ * x.toPNat (Nat.pos_of_ne_zero hx))) *
          (Semigroup.ppow u₂ (n₂ * y.toPNat (Nat.pos_of_ne_zero hy)) *
            Semigroup.ppow u₁ (n₁ * y.toPNat (Nat.pos_of_ne_zero hy))) := rfl

@[simp] theorem gridIdem_zero_left (u₁ u₂ : MonogenicFreeInverse) (n₁ n₂ : ℕ+)
    (y : ℕ) (hxy : 0 < 0 + y) :
    gridIdem u₁ u₂ n₁ n₂ 0 y hxy =
      Semigroup.ppow u₂ (n₂ * y.toPNat (by omega)) * Semigroup.ppow u₁ (n₁ * y.toPNat (by omega)) :=
  rfl

@[simp] theorem gridIdem_zero_right (u₁ u₂ : MonogenicFreeInverse) (n₁ n₂ : ℕ+)
    (x : ℕ) (hxy : 0 < x + 0) :
    gridIdem u₁ u₂ n₁ n₂ x 0 hxy =
      Semigroup.ppow u₁ (n₁ * x.toPNat (by omega)) * Semigroup.ppow u₂ (n₂ * x.toPNat (by omega)) :=
  by have hx : x ≠ 0 := by omega
     simp only [gridIdem, hx, ↓reduceDIte]

/-- Explicit decomposition of `gridIdem` when both `0 < x` and `0 < y`. -/
theorem gridIdem_of_pos (u₁ u₂ : MonogenicFreeInverse) (n₁ n₂ : ℕ+)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : 0 < x + y) :
    gridIdem u₁ u₂ n₁ n₂ x y hxy =
      (Semigroup.ppow u₁ (n₁ * x.toPNat hx) * Semigroup.ppow u₂ (n₂ * x.toPNat hx)) *
        (Semigroup.ppow u₂ (n₂ * y.toPNat hy) * Semigroup.ppow u₁ (n₁ * y.toPNat hy)) := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx; have hy0 : y ≠ 0 := Nat.ne_of_gt hy
  simp only [gridIdem, hx0, hy0, ↓reduceDIte]

/-- Every `gridIdem u₁ u₂ n₁ n₂ x y hxy` lies in `Subsemigroup.closure {u₁, u₂}`. -/
theorem gridIdem_mem_closure (u₁ u₂ : MonogenicFreeInverse) (n₁ n₂ : ℕ+)
    (x y : ℕ) (hxy : 0 < x + y) :
    gridIdem u₁ u₂ n₁ n₂ x y hxy ∈
      Subsemigroup.closure ({u₁, u₂} : Set MonogenicFreeInverse) := by
  let U := Subsemigroup.closure ({u₁, u₂} : Set MonogenicFreeInverse)
  have hu₁ : u₁ ∈ U := Subsemigroup.subset_closure (Set.mem_insert u₁ {u₂})
  have hu₂ : u₂ ∈ U := Subsemigroup.subset_closure (Set.mem_insert_of_mem u₁ rfl)
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [gridIdem_zero_left]
    exact U.mul_mem (ppow_mem_subsemigroup U hu₂ _) (ppow_mem_subsemigroup U hu₁ _)
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [gridIdem_zero_right]
      exact U.mul_mem (ppow_mem_subsemigroup U hu₁ _) (ppow_mem_subsemigroup U hu₂ _)
    · rw [gridIdem_of_pos u₁ u₂ n₁ n₂ hx hy]
      exact U.mul_mem
        (U.mul_mem (ppow_mem_subsemigroup U hu₁ _) (ppow_mem_subsemigroup U hu₂ _))
        (U.mul_mem (ppow_mem_subsemigroup U hu₂ _) (ppow_mem_subsemigroup U hu₁ _))

section BalancedGrid
variable {u₁ u₂ : MonogenicFreeInverse} {n₁ n₂ : ℕ+}

private lemma leftBlock_coords (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) (k : ℕ+) :
    let l := Semigroup.ppow u₂ (n₂ * k) * Semigroup.ppow u₁ (n₁ * k)
    (l.a : ℤ) = (k : ℕ) * ((n₁ : ℕ) * u₁.p) + max (u₁.a : ℤ) ((u₂.a : ℤ) + u₂.p) ∧ l.p = 0 ∧
      (l.b : ℤ) = max ((u₁.b : ℤ) - u₁.p) (u₂.b : ℤ) := by
  intro l
  have hp_eq : ((n₁ * k : ℕ+) : ℕ) * u₁.p = (k : ℕ) * ((n₁ : ℕ) * u₁.p) := by
    rw [PNat.mul_coe]; push_cast; ring
  have hq_eq : ((n₂ * k : ℕ+) : ℕ) * (-u₂.p) = (k : ℕ) * ((n₁ : ℕ) * u₁.p) := by
    rw [PNat.mul_coe]; push_cast
    calc ((n₂ : ℕ) : ℤ) * (k : ℕ) * (-u₂.p) = (k : ℕ) * (((n₂ : ℕ) : ℤ) * (-u₂.p)) := by ring
      _ = (k : ℕ) * (((n₁ : ℕ) : ℤ) * u₁.p) := by rw [hbal]
  have hq_neg : ((n₂ * k : ℕ+) : ℕ) * u₂.p = -((k : ℕ) * ((n₁ : ℕ) * u₁.p)) := by
    rw [← hq_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [l]
    rw [coe_mul_a, coe_ppow_a_of_p_neg hp₂, ppow_a_of_p_pos hp₁, ppow_p, hq_eq, hq_neg]; omega
  · dsimp only [l]; rw [mul_p, ppow_p, ppow_p, hq_neg, hp_eq, neg_add_cancel]
  · dsimp only [l]
    rw [coe_mul_b, ppow_b_of_p_neg hp₂, coe_ppow_b_of_p_pos hp₁, ppow_p, hp_eq, hq_neg]; omega

/-- Under `(n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)`, `gridIdem u₁ u₂ n₁ n₂ x y hxy` has `.p = 0`. -/
theorem gridIdem_p (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) (x y : ℕ) (hxy : 0 < x + y) :
    (gridIdem u₁ u₂ n₁ n₂ x y hxy).p = 0 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [gridIdem_zero_left]; exact (leftBlock_coords hp₁ hp₂ hbal _).2.1
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [gridIdem_zero_right]; exact (rightBlock_coords hp₁ hp₂ hbal _).2.1
    · rw [gridIdem_of_pos u₁ u₂ n₁ n₂ hx hy, mul_p,
        (rightBlock_coords hp₁ hp₂ hbal _).2.1, (leftBlock_coords hp₁ hp₂ hbal _).2.1, add_zero]

/-- Under `(n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)`, `gridIdem u₁ u₂ n₁ n₂ x y hxy` is idempotent. -/
theorem isIdempotentElem_gridIdem (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) (x y : ℕ) (hxy : 0 < x + y) :
    IsIdempotentElem (gridIdem u₁ u₂ n₁ n₂ x y hxy) :=
  isIdempotentElem_iff_p_eq_zero.mpr (gridIdem_p hp₁ hp₂ hbal x y hxy)

/-- Exact left-excursion coordinate `.a` of `gridIdem u₁ u₂ n₁ n₂ x y hxy`. -/
theorem coe_gridIdem_a (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) (x y : ℕ) (hxy : 0 < x + y) :
    ((gridIdem u₁ u₂ n₁ n₂ x y hxy).a : ℤ) =
      (y : ℕ) * ((n₁ : ℕ) * u₁.p) + max (u₁.a : ℤ) ((u₂.a : ℤ) + u₂.p) := by
  have hm_pos : 0 < ((n₁ : ℕ) : ℤ) * u₁.p := mul_pos (Nat.cast_pos.mpr n₁.pos) hp₁
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [gridIdem_zero_left]
    have hL := (leftBlock_coords hp₁ hp₂ hbal (y.toPNat (by omega))).1
    rwa [coe_toPNat_nat] at hL
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [gridIdem_zero_right]; simpa using (rightBlock_coords hp₁ hp₂ hbal (x.toPNat hx)).1
    · rw [gridIdem_of_pos u₁ u₂ n₁ n₂ hx hy, coe_mul_a]
      rcases rightBlock_coords hp₁ hp₂ hbal (x.toPNat hx) with ⟨hra, hrp, -⟩
      rcases leftBlock_coords hp₁ hp₂ hbal (y.toPNat hy) with ⟨hla, -, -⟩
      rw [hra, hrp, hla, coe_toPNat_nat, sub_zero]
      have := mul_pos (Nat.cast_pos.mpr hy) hm_pos; omega

/-- Exact right-excursion coordinate `.b` of `gridIdem u₁ u₂ n₁ n₂ x y hxy`. -/
theorem coe_gridIdem_b (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) (x y : ℕ) (hxy : 0 < x + y) :
    ((gridIdem u₁ u₂ n₁ n₂ x y hxy).b : ℤ) =
      (x : ℕ) * ((n₁ : ℕ) * u₁.p) + max ((u₁.b : ℤ) - u₁.p) (u₂.b : ℤ) := by
  have hm_pos : 0 < ((n₁ : ℕ) : ℤ) * u₁.p := mul_pos (Nat.cast_pos.mpr n₁.pos) hp₁
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [gridIdem_zero_left]; simpa using (leftBlock_coords hp₁ hp₂ hbal (y.toPNat (by omega))).2.2
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [gridIdem_zero_right]
      have hR := (rightBlock_coords hp₁ hp₂ hbal (x.toPNat hx)).2.2
      rwa [coe_toPNat_nat] at hR
    · rw [gridIdem_of_pos u₁ u₂ n₁ n₂ hx hy, coe_mul_b]
      rcases rightBlock_coords hp₁ hp₂ hbal (x.toPNat hx) with ⟨-, hrp, hrb⟩
      rcases leftBlock_coords hp₁ hp₂ hbal (y.toPNat hy) with ⟨-, -, hlb⟩
      rw [hrb, hrp, hlb, coe_toPNat_nat, add_zero]
      have := mul_pos (Nat.cast_pos.mpr hx) hm_pos; omega

/-- Natural-partial-order comparison of two grid idempotents. -/
theorem naturalLE_gridIdem_iff (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p))
    {x₁ y₁ x₂ y₂ : ℕ} (h₁ : 0 < x₁ + y₁) (h₂ : 0 < x₂ + y₂) :
    NaturalLE (gridIdem u₁ u₂ n₁ n₂ x₁ y₁ h₁) (gridIdem u₁ u₂ n₁ n₂ x₂ y₂ h₂) ↔
      x₂ ≤ x₁ ∧ y₂ ≤ y₁ := by
  have hm_pos : 0 < ((n₁ : ℕ) : ℤ) * u₁.p := mul_pos (Nat.cast_pos.mpr n₁.pos) hp₁
  rw [naturalLE_idempotent_iff (isIdempotentElem_gridIdem hp₁ hp₂ hbal x₁ y₁ h₁)
    (isIdempotentElem_gridIdem hp₁ hp₂ hbal x₂ y₂ h₂),
    ← Int.ofNat_le, ← Int.ofNat_le, coe_gridIdem_a hp₁ hp₂ hbal x₁ y₁ h₁,
    coe_gridIdem_a hp₁ hp₂ hbal x₂ y₂ h₂, coe_gridIdem_b hp₁ hp₂ hbal x₁ y₁ h₁,
    coe_gridIdem_b hp₁ hp₂ hbal x₂ y₂ h₂]
  have hy_iff : (y₂ : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) ≤ (y₁ : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) ↔
      y₂ ≤ y₁ := by rw [mul_le_mul_iff_left₀ hm_pos, Int.ofNat_le]
  have hx_iff : (x₂ : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) ≤ (x₁ : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) ↔
      x₂ ≤ x₁ := by rw [mul_le_mul_iff_left₀ hm_pos, Int.ofNat_le]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨hx_iff.mp (by omega), hy_iff.mp (by omega)⟩,
    fun ⟨hx, hy⟩ ↦ ⟨by have := hy_iff.mpr hy; omega, by have := hx_iff.mpr hx; omega⟩⟩

/-- Injectivity of `gridIdem u₁ u₂ n₁ n₂` in the grid coordinates `(x, y)`. -/
theorem gridIdem_eq_iff (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p))
    {x₁ y₁ x₂ y₂ : ℕ} (h₁ : 0 < x₁ + y₁) (h₂ : 0 < x₂ + y₂) :
    gridIdem u₁ u₂ n₁ n₂ x₁ y₁ h₁ = gridIdem u₁ u₂ n₁ n₂ x₂ y₂ h₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hx, hy⟩ ↦ by subst hx; subst hy; rfl⟩
  have hle₁ := (naturalLE_gridIdem_iff hp₁ hp₂ hbal h₁ h₂).mp (hEq ▸ NaturalLE.refl _)
  have hle₂ := (naturalLE_gridIdem_iff hp₁ hp₂ hbal h₂ h₁).mp (hEq ▸ NaturalLE.refl _)
  omega

/-- The set of all two-parameter grid elements `gridIdem u₁ u₂ n₁ n₂ x y hxy` (`0 < x + y`). -/
def gridIdemSet (u₁ u₂ : MonogenicFreeInverse) (n₁ n₂ : ℕ+) : Set MonogenicFreeInverse :=
  {e | ∃ (x y : ℕ) (hxy : 0 < x + y), e = gridIdem u₁ u₂ n₁ n₂ x y hxy}

lemma gridIdemSet_def (u₁ u₂ : MonogenicFreeInverse) (n₁ n₂ : ℕ+) :
    gridIdemSet u₁ u₂ n₁ n₂ =
      {e | ∃ (x y : ℕ) (hxy : 0 < x + y), e = gridIdem u₁ u₂ n₁ n₂ x y hxy} := rfl

@[simp, grind =] theorem mem_gridIdemSet_iff {e : MonogenicFreeInverse} :
    e ∈ gridIdemSet u₁ u₂ n₁ n₂ ↔
      ∃ (x y : ℕ) (hxy : 0 < x + y), e = gridIdem u₁ u₂ n₁ n₂ x y hxy := Iff.rfl

/-- Order isomorphism between the subtype of grid idempotents in `Semigroup.IdempotentPoset` (under
`NaturalLE`) and the dual poset `({q : ℕ × ℕ // q ≠ (0, 0)})ᵒᵈ`. -/
noncomputable def gridIdemOrderIso (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) :
    {e : Semigroup.IdempotentPoset MonogenicFreeInverse //
      e.val ∈ gridIdemSet u₁ u₂ n₁ n₂} ≃o ({q : ℕ × ℕ // q ≠ (0, 0)})ᵒᵈ :=
  let φ : ({q : ℕ × ℕ // q ≠ (0, 0)})ᵒᵈ →
      {e : Semigroup.IdempotentPoset MonogenicFreeInverse //
        e.val ∈ gridIdemSet u₁ u₂ n₁ n₂} := fun q ↦
    let p := OrderDual.ofDual q
    have hpos : 0 < p.1.1 + p.1.2 := by
      by_contra h0; exact p.2 (Prod.ext (by omega) (by omega))
    ⟨⟨gridIdem u₁ u₂ n₁ n₂ p.1.1 p.1.2 hpos,
        isIdempotentElem_gridIdem hp₁ hp₂ hbal p.1.1 p.1.2 hpos⟩, ⟨p.1.1, p.1.2, hpos, rfl⟩⟩
  have hφ_rel : ∀ {q₁ q₂}, φ q₁ ≤ φ q₂ ↔ q₁ ≤ q₂ := fun {q₁ q₂} ↦ by
    change (φ q₁).1 ≤ (φ q₂).1 ↔ (OrderDual.ofDual q₂).1 ≤ (OrderDual.ofDual q₁).1
    rw [idempotentPoset_le_iff_naturalLE, naturalLE_gridIdem_iff hp₁ hp₂ hbal]; rfl
  have hφ_inj : Function.Injective φ := fun _ _ hEq ↦
    le_antisymm (hφ_rel.mp (le_of_eq hEq)) (hφ_rel.mp (le_of_eq hEq.symm))
  have hφ_surj : Function.Surjective φ := fun ⟨_, x, y, hxy, he⟩ ↦
    ⟨OrderDual.toDual ⟨(x, y), fun h0 ↦ by simp only [Prod.mk.injEq] at h0; omega⟩,
      Subtype.ext (Semigroup.IdempotentPoset.ext he.symm)⟩
  (RelIso.ofSurjective ⟨⟨φ, hφ_inj⟩, hφ_rel⟩ hφ_surj).symm

@[simp] theorem gridIdemOrderIso_symm_val (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) (q : ({q : ℕ × ℕ // q ≠ (0, 0)})ᵒᵈ) :
    ((gridIdemOrderIso hp₁ hp₂ hbal).symm q).1.val =
      gridIdem u₁ u₂ n₁ n₂ (OrderDual.ofDual q).1.1 (OrderDual.ofDual q).1.2
        (by by_contra h0; exact (OrderDual.ofDual q).2 (Prod.ext (by omega) (by omega))) := rfl

@[simp] theorem gridIdemOrderIso_apply_gridIdem (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) (x y : ℕ) (hxy : 0 < x + y) :
    gridIdemOrderIso hp₁ hp₂ hbal
      ⟨⟨gridIdem u₁ u₂ n₁ n₂ x y hxy, isIdempotentElem_gridIdem hp₁ hp₂ hbal x y hxy⟩,
        ⟨x, y, hxy, rfl⟩⟩ =
      OrderDual.toDual ⟨(x, y), fun h0 ↦ by simp only [Prod.mk.injEq] at h0; omega⟩ := by
  let q : ({q : ℕ × ℕ // q ≠ (0, 0)})ᵒᵈ :=
    OrderDual.toDual ⟨(x, y), fun h0 ↦ by simp only [Prod.mk.injEq] at h0; omega⟩
  have hEq : (⟨⟨gridIdem u₁ u₂ n₁ n₂ x y hxy, isIdempotentElem_gridIdem hp₁ hp₂ hbal x y hxy⟩,
      ⟨x, y, hxy, rfl⟩⟩ :
        {e : Semigroup.IdempotentPoset MonogenicFreeInverse //
          e.val ∈ gridIdemSet u₁ u₂ n₁ n₂}) =
      (gridIdemOrderIso hp₁ hp₂ hbal).symm q :=
    Subtype.ext (Semigroup.IdempotentPoset.ext rfl)
  rw [hEq, (gridIdemOrderIso hp₁ hp₂ hbal).apply_symm_apply]

/-- Infinitely many $\mathcal{D}$-classes `dClass n` have nonempty intersection with
`Subsemigroup.closure {u₁, u₂}` whenever `0 < u₁.p`, `u₂.p < 0`, and
`(n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)`. -/
theorem infinite_dClass_inter_closure_pair (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) :
    {n : ℕ | (dClass n ∩ (Subsemigroup.closure ({u₁, u₂} : Set MonogenicFreeInverse) :
      Set MonogenicFreeInverse)).Nonempty}.Infinite := by
  have hm_pos : 0 < ((n₁ : ℕ) : ℤ) * u₁.p := mul_pos (Nat.cast_pos.mpr n₁.pos) hp₁
  let lvl : ℕ+ → ℕ := fun k ↦
    (gridIdem u₁ u₂ n₁ n₂ (k : ℕ) 0 k.pos).a + (gridIdem u₁ u₂ n₁ n₂ (k : ℕ) 0 k.pos).b
  have hlvl_mem : ∀ k : ℕ+, lvl k ∈ {n : ℕ | (dClass n ∩
      (Subsemigroup.closure ({u₁, u₂} : Set MonogenicFreeInverse) :
        Set MonogenicFreeInverse)).Nonempty} := fun k ↦
    ⟨gridIdem u₁ u₂ n₁ n₂ (k : ℕ) 0 k.pos, rfl, gridIdem_mem_closure u₁ u₂ n₁ n₂ (k : ℕ) 0 k.pos⟩
  have hlvl_inj : Function.Injective lvl := fun k₁ k₂ hk ↦ by
    have hcast : ((lvl k₁ : ℕ) : ℤ) = ((lvl k₂ : ℕ) : ℤ) := congrArg Nat.cast hk
    dsimp only [lvl] at hcast; push_cast at hcast
    rw [coe_gridIdem_a hp₁ hp₂ hbal _ 0, coe_gridIdem_b hp₁ hp₂ hbal _ 0,
      coe_gridIdem_a hp₁ hp₂ hbal _ 0, coe_gridIdem_b hp₁ hp₂ hbal _ 0] at hcast
    have hmul_eq : ((k₁ : ℕ) : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) =
        ((k₂ : ℕ) : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) := by omega
    exact PNat.eq (Int.ofNat.inj (mul_right_cancel₀ (ne_of_gt hm_pos) hmul_eq))
  exact (Set.infinite_range_of_injective hlvl_inj).mono (Set.range_subset_iff.mpr hlvl_mem)

/-- Given any grid idempotent `e = gridIdem u₁ u₂ n₁ n₂ x y hxy` and any threshold `M : ℕ`, there
exist `m > M` and grid coordinates `(z, t)` (`0 < z + t`) such that `gridIdem u₁ u₂ n₁ n₂ z t hzt`
lies in `dClass m ∩ Subsemigroup.closure {u₁, u₂}` and is incomparable with `e`. -/
theorem exists_incomparable_gridIdem_gt (hp₁ : 0 < u₁.p) (hp₂ : u₂.p < 0)
    (hbal : (n₁ : ℕ) * u₁.p = (n₂ : ℕ) * (-u₂.p)) (x y : ℕ) (hxy : 0 < x + y) (M : ℕ) :
    ∃ (m z t : ℕ) (hzt : 0 < z + t), M < m ∧
      gridIdem u₁ u₂ n₁ n₂ z t hzt ∈
        dClass m ∩ (Subsemigroup.closure ({u₁, u₂} : Set MonogenicFreeInverse) :
          Set MonogenicFreeInverse) ∧
      AreIncomparableIdempotents (gridIdem u₁ u₂ n₁ n₂ x y hxy)
        (gridIdem u₁ u₂ n₁ n₂ z t hzt) := by
  have hm_pos : 0 < ((n₁ : ℕ) : ℤ) * u₁.p := mul_pos (Nat.cast_pos.mpr n₁.pos) hp₁
  have ha₀ : 0 ≤ max (u₁.a : ℤ) ((u₂.a : ℤ) + u₂.p) :=
    le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hb₀ : 0 ≤ max ((u₁.b : ℤ) - u₁.p) (u₂.b : ℤ) :=
    le_trans (Nat.cast_nonneg _) (le_max_right _ _)
  have he_idem := isIdempotentElem_gridIdem hp₁ hp₂ hbal x y hxy
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hy : 0 < y := by omega
    let z : ℕ := y + M + 1; have hzt : 0 < z + 0 := by omega
    let f := gridIdem u₁ u₂ n₁ n₂ z 0 hzt
    have hf_idem := isIdempotentElem_gridIdem hp₁ hp₂ hbal z 0 hzt
    refine ⟨f.a + f.b, z, 0, hzt, Int.ofNat_lt.mp ?_,
      ⟨rfl, gridIdem_mem_closure u₁ u₂ n₁ n₂ z 0 hzt⟩, ?_⟩
    · push_cast; rw [coe_gridIdem_a hp₁ hp₂ hbal z 0 hzt, coe_gridIdem_b hp₁ hp₂ hbal z 0 hzt]
      have hz_ge : (z : ℤ) ≤ (z : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) :=
        le_mul_of_one_le_right (Nat.cast_nonneg z) hm_pos
      dsimp only [z] at hz_ge ⊢; omega
    · rw [areIncomparableIdempotents_iff_lt_or_lt he_idem hf_idem]
      refine Or.inr ⟨Int.ofNat_lt.mp ?_, Int.ofNat_lt.mp ?_⟩
      · rw [coe_gridIdem_a hp₁ hp₂ hbal z 0 hzt, coe_gridIdem_a hp₁ hp₂ hbal 0 y hxy]
        have := mul_pos (Nat.cast_pos.mpr hy) hm_pos; omega
      · rw [coe_gridIdem_b hp₁ hp₂ hbal 0 y hxy, coe_gridIdem_b hp₁ hp₂ hbal z 0 hzt]
        have := mul_pos (Nat.cast_pos.mpr (by omega : 0 < z)) hm_pos; omega
  · let z : ℕ := x - 1; let t : ℕ := y + M + 2; have hzt : 0 < z + t := by omega
    let f := gridIdem u₁ u₂ n₁ n₂ z t hzt
    have hf_idem := isIdempotentElem_gridIdem hp₁ hp₂ hbal z t hzt
    refine ⟨f.a + f.b, z, t, hzt, Int.ofNat_lt.mp ?_,
      ⟨rfl, gridIdem_mem_closure u₁ u₂ n₁ n₂ z t hzt⟩, ?_⟩
    · push_cast; rw [coe_gridIdem_a hp₁ hp₂ hbal z t hzt, coe_gridIdem_b hp₁ hp₂ hbal z t hzt]
      have ht_ge : (t : ℤ) ≤ (t : ℤ) * (((n₁ : ℕ) : ℤ) * u₁.p) :=
        le_mul_of_one_le_right (Nat.cast_nonneg t) hm_pos
      have hz_nn := mul_nonneg (Nat.cast_nonneg z) (le_of_lt hm_pos)
      dsimp only [t] at ht_ge ⊢; omega
    · rw [areIncomparableIdempotents_iff_lt_or_lt he_idem hf_idem]
      refine Or.inl ⟨Int.ofNat_lt.mp ?_, Int.ofNat_lt.mp ?_⟩
      · rw [coe_gridIdem_a hp₁ hp₂ hbal x y hxy, coe_gridIdem_a hp₁ hp₂ hbal z t hzt]
        have := mul_lt_mul_of_pos_right (by dsimp only [t]; omega : (y : ℤ) < (t : ℤ)) hm_pos
        omega
      · rw [coe_gridIdem_b hp₁ hp₂ hbal z t hzt, coe_gridIdem_b hp₁ hp₂ hbal x y hxy]
        have := mul_lt_mul_of_pos_right (by dsimp only [z]; omega : (z : ℤ) < (x : ℤ)) hm_pos
        omega

end BalancedGrid

/-! ### 3. Truncated Homomorphism $\psi_n$, Map $\sigma_n$, and Incomparable Idempotents -/

/-- Subsemigroup $\langle \alpha_n, \beta_n \rangle$ of `Semigroup.PartialTrans (Fin (n + 1))`. -/
def scheinGeneratedSubsemigroup (n : ℕ) :
    Subsemigroup (Semigroup.PartialTrans (Fin (n + 1))) :=
  Subsemigroup.closure {scheinAlpha n, scheinBeta n}

lemma scheinGeneratedSubsemigroup_def (n : ℕ) :
    scheinGeneratedSubsemigroup n = Subsemigroup.closure {scheinAlpha n, scheinBeta n} := rfl

/-- `scheinAlpha n` belongs to `scheinGeneratedSubsemigroup n`. -/
theorem scheinAlpha_mem_scheinGeneratedSubsemigroup (n : ℕ) :
    scheinAlpha n ∈ scheinGeneratedSubsemigroup n :=
  Subsemigroup.subset_closure (Set.mem_insert _ _)

/-- `scheinBeta n` belongs to `scheinGeneratedSubsemigroup n`. -/
theorem scheinBeta_mem_scheinGeneratedSubsemigroup (n : ℕ) :
    scheinBeta n ∈ scheinGeneratedSubsemigroup n :=
  Subsemigroup.subset_closure (Set.mem_insert_of_mem _ rfl)

/-- The range of `scheinPsi n` is `{scheinAlpha n, scheinBeta n}`. -/
theorem range_scheinPsi (n : ℕ) : Set.range (scheinPsi n) = {scheinAlpha n, scheinBeta n} := by
  ext f
  simp only [Set.mem_range, Bool.exists_bool, scheinPsi_false, scheinPsi_true,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun e ↦ Or.inr e.symm) fun e ↦ Or.inl e.symm,
    fun h ↦ h.elim (fun e ↦ Or.inr e.symm) fun e ↦ Or.inl e.symm⟩

/-- `Subsemigroup.closure (Set.range (scheinPsi n))` equals `scheinGeneratedSubsemigroup n`. -/
theorem closure_range_scheinPsi (n : ℕ) :
    Subsemigroup.closure (Set.range (scheinPsi n)) = scheinGeneratedSubsemigroup n := by
  rw [range_scheinPsi, scheinGeneratedSubsemigroup_def]

/-- Every word in `FreeSemigroup Bool` evaluates under `scheinPsi n` into
`scheinGeneratedSubsemigroup n`. -/
theorem lift_scheinPsi_mem_scheinGeneratedSubsemigroup (n : ℕ) (w : FreeSemigroup Bool) :
    FreeSemigroup.lift (scheinPsi n) w ∈ scheinGeneratedSubsemigroup n := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 b =>
    cases b
    · exact scheinBeta_mem_scheinGeneratedSubsemigroup n
    · exact scheinAlpha_mem_scheinGeneratedSubsemigroup n
  | ih2 _ _ ih₁ ih₂ => rw [map_mul]; exact (scheinGeneratedSubsemigroup n).mul_mem ih₁ ih₂

/-- For `0 < n` and `u, v : FreeSemigroup Bool`, if `FreeSemigroup.lift genEval u =
FreeSemigroup.lift genEval v ∈ cSet n`, then `FreeSemigroup.lift (scheinPsi n) u =
FreeSemigroup.lift (scheinPsi n) v`. -/
theorem lift_scheinPsi_eq_of_lift_genEval_eq {n : ℕ} (hn : 0 < n) {u v : FreeSemigroup Bool}
    (huv : FreeSemigroup.lift genEval u = FreeSemigroup.lift genEval v)
    (hu : FreeSemigroup.lift genEval u ∈ cSet n) :
    FreeSemigroup.lift (scheinPsi n) u = FreeSemigroup.lift (scheinPsi n) v := by
  let I := idealFrom (n + 1)
  have hI : Semigroup.IsTwoSidedIdeal I := isTwoSidedIdeal_idealFrom (n + 1)
  have huI : FreeSemigroup.lift genEval u ∈ Iᶜ := by rwa [← cSet_eq_compl_idealFrom]
  let R_C := Semigroup.idealComplRels I scheinRels genEval
  have hT := Semigroup.isDefinedByPresentation_of R_C
  obtain ⟨u', v', rfl, rfl, hπ⟩ :=
    isDefinedByPresentation_monogenicFreeInverse.exists_idealComplIncl_and_lift_eq hI hT huv huI
  let φ_C : {a : Bool // genEval a ∉ I} → Semigroup.PartialTrans (Fin (n + 1)) :=
    fun a ↦ scheinPsi n a.1
  have hφ_C : ∀ r s, (r, s) ∈ R_C → FreeSemigroup.lift φ_C r = FreeSemigroup.lift φ_C s := by
    intro r s hrs; rw [Semigroup.mem_idealComplRels_iff] at hrs
    have hc : FreeSemigroup.lift genEval (Semigroup.idealComplIncl I genEval r) ∈ cSet n := by
      rw [cSet_eq_compl_idealFrom]; exact hrs.2
    rw [← Semigroup.lift_idealComplIncl I genEval (scheinPsi n) r,
      ← Semigroup.lift_idealComplIncl I genEval (scheinPsi n) s]
    exact scheinPsi_respects_scheinRels_cSet hn hrs.1 hc
  have hdesc := congrArg (hT.desc φ_C hφ_C) hπ
  rw [hT.desc_apply_lift, hT.desc_apply_lift,
    ← Semigroup.lift_idealComplIncl I genEval (scheinPsi n) u',
    ← Semigroup.lift_idealComplIncl I genEval (scheinPsi n) v'] at hdesc
  exact hdesc

/-- The map $\sigma_n : FI_1 \to \mathcal{PT}(\{0, \dots, n\})$ evaluating a chosen representative
word `wRep s` under `FreeSemigroup.lift (scheinPsi n)`. -/
def scheinSigma (n : ℕ) (wRep : MonogenicFreeInverse → FreeSemigroup Bool)
    (s : MonogenicFreeInverse) : Semigroup.PartialTrans (Fin (n + 1)) :=
  FreeSemigroup.lift (scheinPsi n) (wRep s)

lemma scheinSigma_def (n : ℕ) (wRep : MonogenicFreeInverse → FreeSemigroup Bool)
    (s : MonogenicFreeInverse) :
    scheinSigma n wRep s = FreeSemigroup.lift (scheinPsi n) (wRep s) := rfl

@[simp, grind =] theorem scheinSigma_apply (n : ℕ)
    (wRep : MonogenicFreeInverse → FreeSemigroup Bool) (s : MonogenicFreeInverse) :
    scheinSigma n wRep s = FreeSemigroup.lift (scheinPsi n) (wRep s) := rfl

/-- For every `wRep` and `s`, `scheinSigma n wRep s` belongs to `scheinGeneratedSubsemigroup n`. -/
theorem scheinSigma_mem_scheinGeneratedSubsemigroup (n : ℕ)
    (wRep : MonogenicFreeInverse → FreeSemigroup Bool) (s : MonogenicFreeInverse) :
    scheinSigma n wRep s ∈ scheinGeneratedSubsemigroup n :=
  lift_scheinPsi_mem_scheinGeneratedSubsemigroup n (wRep s)

/-- On `s ∈ cSet n` (`0 < n`), `scheinSigma n wRep s` is independent of the representative family
`wRep` satisfying `∀ x, FreeSemigroup.lift genEval (wRep x) = x`. -/
theorem scheinSigma_congr_of_mem_cSet {n : ℕ} (hn : 0 < n)
    {wRep₁ wRep₂ : MonogenicFreeInverse → FreeSemigroup Bool}
    (hw₁ : ∀ x, FreeSemigroup.lift genEval (wRep₁ x) = x)
    (hw₂ : ∀ x, FreeSemigroup.lift genEval (wRep₂ x) = x)
    {s : MonogenicFreeInverse} (hs : s ∈ cSet n) :
    scheinSigma n wRep₁ s = scheinSigma n wRep₂ s :=
  lift_scheinPsi_eq_of_lift_genEval_eq hn ((hw₁ s).trans (hw₂ s).symm) ((hw₁ s).symm ▸ hs)

/-- Closed-form value of `scheinSigma m wRep g` on any idempotent `g ∈ cSet m` (`0 < m`). -/
theorem scheinSigma_idempotent_eq {m : ℕ} (hm : 0 < m)
    {wRep : MonogenicFreeInverse → FreeSemigroup Bool}
    (hw : ∀ s, FreeSemigroup.lift genEval (wRep s) = s)
    {g : MonogenicFreeInverse} (hg_idem : IsIdempotentElem g) (hg_mem : g ∈ cSet m) :
    scheinSigma m wRep g =
      (scheinBeta m ^ g.a * scheinAlpha m ^ g.a) * (scheinAlpha m ^ g.b * scheinBeta m ^ g.b) := by
  have hgid : idem g.a g.b g.add_pos = g :=
    MonogenicFreeInverse.ext rfl (isIdempotentElem_iff_p_eq_zero.mp hg_idem).symm rfl
  have heval : FreeSemigroup.lift genEval (wRep g) =
      FreeSemigroup.lift genEval (idemPairWord g.a g.b g.add_pos) := by
    rw [hw g, lift_genEval_idemPairWord, hgid]
  rw [scheinSigma_def, lift_scheinPsi_eq_of_lift_genEval_eq hm heval ((hw g).symm ▸ hg_mem),
    lift_scheinPsi_idemPairWord]

/-- For `0 < n`, `3 * n ≤ m`, and `hw : ∀ s, FreeSemigroup.lift genEval (wRep s) = s`, if
`s₁, s₂ ∈ cSet n` then `s₁ * s₂ ∈ cSet m` and `scheinSigma m wRep` preserves their product. -/
theorem scheinSigma_mul_of_mem_cSet {n m : ℕ} (hn : 0 < n) (hmn : 3 * n ≤ m)
    {wRep : MonogenicFreeInverse → FreeSemigroup Bool}
    (hw : ∀ s, FreeSemigroup.lift genEval (wRep s) = s)
    {s₁ s₂ : MonogenicFreeInverse} (hs₁ : s₁ ∈ cSet n) (hs₂ : s₂ ∈ cSet n) :
    s₁ * s₂ ∈ cSet m ∧
      scheinSigma m wRep (s₁ * s₂) = scheinSigma m wRep s₁ * scheinSigma m wRep s₂ := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos (by decide) hn) hmn
  rw [mem_cSet_iff] at hs₁ hs₂
  have hprod : s₁ * s₂ ∈ cSet m := by
    rw [mem_cSet_iff]; have := s₁.neg_a_le; have := s₁.le_b
    exact Int.ofNat_le.mp (by push_cast; rw [coe_mul_a, coe_mul_b]; omega)
  refine ⟨hprod, ?_⟩
  rw [scheinSigma_def, scheinSigma_def, scheinSigma_def, ← map_mul]
  exact lift_scheinPsi_eq_of_lift_genEval_eq hm
    (by rw [hw, map_mul, hw, hw]) ((hw (s₁ * s₂)).symm ▸ hprod)

private lemma scheinIdem_mul_ne_comm_aux {m a b c d : ℕ}
    (hab : a + b ≤ m) (hcd : c + d ≤ m) (hcb : c + b ≤ m)
    (hca : c < a) (hbd : b < d) (hmad : m < a + d) :
    ((scheinBeta m ^ a * scheinAlpha m ^ a) * (scheinAlpha m ^ b * scheinBeta m ^ b)) *
      ((scheinBeta m ^ c * scheinAlpha m ^ c) * (scheinAlpha m ^ d * scheinBeta m ^ d)) ≠
    ((scheinBeta m ^ c * scheinAlpha m ^ c) * (scheinAlpha m ^ d * scheinBeta m ^ d)) *
      ((scheinBeta m ^ a * scheinAlpha m ^ a) * (scheinAlpha m ^ b * scheinBeta m ^ b)) := by
  let E : ℕ → Semigroup.PartialTrans (Fin (m + 1)) := fun k ↦ scheinBeta m ^ k * scheinAlpha m ^ k
  let F : ℕ → Semigroup.PartialTrans (Fin (m + 1)) := fun k ↦ scheinAlpha m ^ k * scheinBeta m ^ k
  have hcomm : ∀ {u v : ℕ}, u + v ≤ m → E u * F v = F v * E u := fun h ↦ by
    dsimp only [E, F]; rw [← mul_assoc, ← mul_assoc]
    exact scheinBeta_pow_comm_of_gt_or_add_le (Or.inr (Or.inr h))
  have hEac : E a * E c = E a := by
    dsimp only [E]
    rw [scheinBetaAlpha_mul_self_max (by omega) (by omega), Nat.max_eq_left (le_of_lt hca)]
  have hEca : E c * E a = E a := by
    dsimp only [E]
    rw [scheinBetaAlpha_mul_self_max (by omega) (by omega), Nat.max_eq_right (le_of_lt hca)]
  have hFbd : F b * F d = F d := by
    dsimp only [F]; rw [scheinAlphaBeta_mul_self_max, Nat.max_eq_right (le_of_lt hbd)]
  have hFdb : F d * F b = F d := by
    dsimp only [F]; rw [scheinAlphaBeta_mul_self_max, Nat.max_eq_left (le_of_lt hbd)]
  have hlhs : (E a * F b) * (E c * F d) = E a * F d := by
    calc (E a * F b) * (E c * F d) = E a * (F b * E c) * F d := by simp only [mul_assoc]
      _ = (E a * E c) * (F b * F d) := by rw [← hcomm hcb]; simp only [mul_assoc]
      _ = E a * F d := by rw [hEac, hFbd]
  have hrhs : (E c * F d) * (E a * F b) = F d * E a := by
    calc (E c * F d) * (E a * F b) = (F d * E c) * (F b * E a) := by rw [hcomm hcd, hcomm hab]
      _ = (F d * F b) * (E c * E a) := by
        rw [mul_assoc (F d), ← mul_assoc (E c), hcomm hcb]; simp only [mul_assoc]
      _ = F d * E a := by rw [hFdb, hEca]
  change (E a * F b) * (E c * F d) ≠ (E c * F d) * (E a * F b)
  rw [hlhs, hrhs]; dsimp only [E, F]; rw [← mul_assoc, ← mul_assoc]
  exact scheinBeta_pow_ne_comm_of_add_gt hmad (by omega) (by omega)

/-- For `0 < n`, `3 * n ≤ m`, and `hw : ∀ s, FreeSemigroup.lift genEval (wRep s) = s`, if
`e ∈ cSet n` and `f ∈ dClass m` are incomparable idempotents, then `scheinSigma m wRep e` and
`scheinSigma m wRep f` do not commute. -/
theorem scheinSigma_mul_ne_comm_of_incomparable {n m : ℕ} (hn : 0 < n) (hmn : 3 * n ≤ m)
    {wRep : MonogenicFreeInverse → FreeSemigroup Bool}
    (hw : ∀ s, FreeSemigroup.lift genEval (wRep s) = s)
    {e f : MonogenicFreeInverse} (he : e ∈ cSet n) (hf : f ∈ dClass m)
    (hinc : AreIncomparableIdempotents e f) :
    scheinSigma m wRep e * scheinSigma m wRep f ≠
      scheinSigma m wRep f * scheinSigma m wRep e := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos (by decide) hn) hmn
  rw [mem_cSet_iff] at he; rw [mem_dClass_iff] at hf
  have he_m : e ∈ cSet m := mem_cSet_iff.mpr (by omega)
  have hf_m : f ∈ cSet m := mem_cSet_iff.mpr (le_of_eq hf)
  rw [scheinSigma_idempotent_eq hm hw hinc.1 he_m, scheinSigma_idempotent_eq hm hw hinc.2.1 hf_m]
  rcases (areIncomparableIdempotents_iff_lt_or_lt hinc.1 hinc.2.1).mp hinc with
    ⟨ha_lt, hb_lt⟩ | ⟨hc_lt, hd_lt⟩
  · exact fun hEq ↦ scheinIdem_mul_ne_comm_aux (le_of_eq hf) (by omega) (by omega)
      ha_lt hb_lt (by omega) hEq.symm
  · exact scheinIdem_mul_ne_comm_aux (by omega) (le_of_eq hf) (by omega) hc_lt hd_lt (by omega)

/-! ### 4. Forward Direction: Infinitely Many Idempotents Preclude Finite Presentability -/

/-- No finitely generated subsemigroup `S` of `MonogenicFreeInverse` containing infinitely many
idempotents is finitely presented as a semigroup. -/
theorem not_isFinitelyPresented_of_fg_of_infinite_idempotents
    {S : Subsemigroup MonogenicFreeInverse} (hFG : S.FG)
    (hInf : {e ∈ (S : Set MonogenicFreeInverse) | IsIdempotentElem e}.Infinite) :
    ¬ Semigroup.IsFinitelyPresented S := by
  intro hFP; classical
  obtain ⟨A, hfinA, R, θ, hRfin, hDef⟩ :=
    Semigroup.isFinitelyPresented_iff_exists_isDefinedByPresentation.{0, 0}.mp hFP
  have := hfinA
  obtain ⟨u₁, hu₁S, u₂, hu₂S, p, hp, hu₁p, hu₂p⟩ :=
    exists_balanced_pos_neg_of_infinite_idempotents hFG hInf
  have hp₁ : 0 < u₁.p := hu₁p ▸ hp
  have hp₂ : u₂.p < 0 := by rw [hu₂p]; omega
  have hbal : ((1 : ℕ+) : ℕ) * u₁.p = ((1 : ℕ+) : ℕ) * (-u₂.p) := by simp [hu₁p, hu₂p]
  have hcl_sub : Subsemigroup.closure ({u₁, u₂} : Set MonogenicFreeInverse) ≤ S :=
    Subsemigroup.closure_le.mpr (Set.insert_subset hu₁S (Set.singleton_subset_iff.mpr hu₂S))
  let e := gridIdem u₁ u₂ 1 1 1 0 (by decide)
  have heS : e ∈ S := hcl_sub (gridIdem_mem_closure u₁ u₂ 1 1 1 0 (by decide))
  let relFst : FreeSemigroup A × FreeSemigroup A → MonogenicFreeInverse :=
    fun q ↦ (FreeSemigroup.lift θ q.1 : MonogenicFreeInverse)
  let K : Set MonogenicFreeInverse :=
    ({e} ∪ Set.range fun a : A ↦ (θ a : MonogenicFreeInverse)) ∪ relFst '' R
  have hKfin : K.Finite :=
    ((Set.finite_singleton e).union (Set.finite_range _)).union (hRfin.image _)
  let n : ℕ := hKfin.toFinset.sup (fun s ↦ s.a + s.b) + 1
  have hn : 0 < n := Nat.succ_pos _
  have hK_cSet : ∀ s ∈ K, s ∈ cSet n := fun s hs ↦ by
    rw [mem_cSet_iff]
    have hle := Finset.le_sup (f := fun x : MonogenicFreeInverse ↦ x.a + x.b)
      (hKfin.mem_toFinset.mpr hs)
    omega
  have he_cSet : e ∈ cSet n := hK_cSet e (Or.inl (Or.inl rfl))
  obtain ⟨m, z, t, hzt, hm_gt, ⟨hf_dClass, hf_cl⟩, hinc⟩ :=
    exists_incomparable_gridIdem_gt hp₁ hp₂ hbal 1 0 (by decide) (3 * n)
  let f := gridIdem u₁ u₂ 1 1 z t hzt
  have hfS : f ∈ S := hcl_sub hf_cl
  have hmn : 3 * n ≤ m := le_of_lt hm_gt
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos (by decide) hn) hmn
  let ι : S →ₙ* MonogenicFreeInverse := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  let η : FreeSemigroup A →ₙ* FreeSemigroup Bool :=
    FreeSemigroup.lift fun a ↦ normalWord (θ a : MonogenicFreeInverse)
  have hη_eval : ∀ w : FreeSemigroup A,
      FreeSemigroup.lift genEval (η w) = (FreeSemigroup.lift θ w : MonogenicFreeInverse) := by
    have hcomp : (FreeSemigroup.lift genEval).comp η = ι.comp (FreeSemigroup.lift θ) :=
      FreeSemigroup.hom_ext (funext fun a ↦ lift_genEval_normalWord (θ a : MonogenicFreeInverse))
    exact fun w ↦ DFunLike.congr_fun hcomp w
  let ψ : FreeSemigroup Bool →ₙ* Semigroup.PartialTrans (Fin (m + 1)) :=
    FreeSemigroup.lift (scheinPsi m)
  have hker : Con.ker (FreeSemigroup.lift θ) ≤ Con.ker (ψ.comp η) := by
    rw [hDef.ker_lift_eq]; refine Con.conGen_le.mpr fun r s hrs ↦ ?_
    have hrs_eq : FreeSemigroup.lift θ r = FreeSemigroup.lift θ s := hDef.lift_eq_of_mem hrs
    have hr_cSet : (FreeSemigroup.lift θ r : MonogenicFreeInverse) ∈ cSet m := by
      have hr_n : (FreeSemigroup.lift θ r : MonogenicFreeInverse) ∈ cSet n :=
        hK_cSet _ (Or.inr ⟨(r, s), hrs, rfl⟩)
      rw [mem_cSet_iff] at hr_n ⊢; omega
    change ψ (η r) = ψ (η s)
    exact lift_scheinPsi_eq_of_lift_genEval_eq hm
      (by rw [hη_eval, hη_eval, hrs_eq]) (by rwa [hη_eval])
  obtain ⟨ve, hve⟩ := hDef.surjective_lift ⟨e, heS⟩
  obtain ⟨vf, hvf⟩ := hDef.surjective_lift ⟨f, hfS⟩
  have hef_comm : (⟨e, heS⟩ : S) * ⟨f, hfS⟩ = ⟨f, hfS⟩ * ⟨e, heS⟩ :=
    Subtype.ext (_root_.InverseSemigroup.comm_of_idempotent hinc.1 hinc.2.1)
  have htheta_comm : FreeSemigroup.lift θ (ve * vf) = FreeSemigroup.lift θ (vf * ve) := by
    rw [map_mul, map_mul, hve, hvf, hef_comm]
  have hψ_comm : (ψ.comp η) (ve * vf) = (ψ.comp η) (vf * ve) := hker htheta_comm
  have he_m : e ∈ cSet m := mem_cSet_iff.mpr (by have := mem_cSet_iff.mp he_cSet; omega)
  have hf_m : f ∈ cSet m := mem_cSet_iff.mpr (le_of_eq (mem_dClass_iff.mp hf_dClass))
  have hve_sigma : ψ (η ve) = scheinSigma m normalWord e :=
    lift_scheinPsi_eq_of_lift_genEval_eq hm
      (by rw [hη_eval, hve, lift_genEval_normalWord]) (by rw [hη_eval, hve]; exact he_m)
  have hvf_sigma : ψ (η vf) = scheinSigma m normalWord f :=
    lift_scheinPsi_eq_of_lift_genEval_eq hm
      (by rw [hη_eval, hvf, lift_genEval_normalWord]) (by rw [hη_eval, hvf]; exact hf_m)
  simp only [MulHom.coe_comp, Function.comp_apply, map_mul, hve_sigma, hvf_sigma] at hψ_comm
  exact scheinSigma_mul_ne_comm_of_incomparable hn hmn lift_genEval_normalWord
    he_cSet hf_dClass hinc hψ_comm

/-- Subtype-idempotent form: no finitely generated subsemigroup `S` of `MonogenicFreeInverse` with
`{e : S | IsIdempotentElem e}.Infinite` is finitely presented as a semigroup. -/
theorem not_isFinitelyPresented_of_fg_of_infinite_subtype_idempotents
    {S : Subsemigroup MonogenicFreeInverse} (hFG : S.FG)
    (hInf : {e : S | IsIdempotentElem e}.Infinite) :
    ¬ Semigroup.IsFinitelyPresented S :=
  not_isFinitelyPresented_of_fg_of_infinite_idempotents hFG
    ((infinite_idempotents_subtype_iff S).mp hInf)

end InverseSemigroup.MonogenicFreeInverse

end Papers.arxiv_2404_05244
end
