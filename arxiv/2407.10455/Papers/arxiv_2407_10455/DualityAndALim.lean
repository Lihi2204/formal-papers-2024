module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively L-weakly
   compact sets of operators", arXiv:2407.10455, https://arxiv.org/abs/2407.10455v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2407_10455.Defs

import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import PaperLib.Analysis.Normed.BanachLattice.DisjointSequence
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Duality, Almost Limited Sets, and Operator Domination

Formalization of the duality, almost-limitedness, and domination results from
`arXiv:2407.10455v2` (Eduard Emelyanov, *On collectively L-weakly compact sets of operators*):

- `Theorem \ref{CLW-MW-duality}`: duality between collectively L-weakly compact and collectively
  M-weakly compact sets of operators (`isCollectivelyLwc_iff_dualOpCodom_isCollectivelyMwc`,
  `isCollectivelyMwc_iff_dualOpDom_isCollectivelyLwc`).
- `Corollary \ref{CLW-MW-are-CWC}` (L-weakly compact half): every collectively L-weakly compact
  set is collectively weakly compact (`IsCollectivelyLwc.isCollectivelyWeaklyCompact`).
- `Theorem \ref{CCJ-collective}`: inclusion `Lwc ⊆ aLim` and the three-way equivalence between
  order continuity of the norm of `F` and `aLim ⊆ Lwc` (`ccj_collective_tfae`), proving
  Chen–Chen–Ji `[CCJ2014, Theorem 2.6]` directly under standard Lean axioms via
  `OrderedDual.truncProj` and `BanachLattice.principalBandProj`.
- `Proposition \ref{collective domination}`: Case 1 sharp repair assuming `A ⊆ E_+`
  (`isBounded_posPart_sub_of_dominated_singleton_of_nonneg`,
  `sSup_posPart_sub_le_of_dominated_singleton_of_nonneg`), together with a counterexample on
  `lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2` showing that the
  unrestricted statement without `A ⊆ E_+` fails even for bounded `A` and `T(A) = {0}`
  (`not_collectiveDomination_unrestricted`).
- `Theorem \ref{LW-Domi}`: domination inheritance for collectively Lwc and collectively Mwc sets
  (`IsDominatedBy.isCollectivelyLwc`, `IsDominatedBy.isCollectivelyMwc`).

All declarations live inside `namespace Papers.arxiv_2407_10455` under standard Lean axioms.

## Source correspondence

- `main.tex`:
  - `\label{CLW-MW-duality}` (`main.tex:353-385`):
    `isCollectivelyLwc_iff_dualOpCodom_isCollectivelyMwc`,
    `isCollectivelyMwc_iff_dualOpDom_isCollectivelyLwc`.
  - `\label{CLW-MW-are-CWC}` (`main.tex:390-401`, Lwc half):
    `IsCollectivelyLwc.isCollectivelyWeaklyCompact`.
  - `\label{CCJ-collective}` (`main.tex:406-449`):
    `IsCollectivelyLwc.isCollectivelyAlmostLimited`,
    `IsAlmostLimitedSet.isLwcSet_of_hasOrderContinuousNorm`,
    `IsCollectivelyAlmostLimited.isCollectivelyLwc`,
    `hasOrderContinuousNorm_of_forall_isCollectivelyAlmostLimited_endo`, `ccj_collective_tfae`.
  - `\label{collective domination}` (`main.tex:478-488`):
    `isBounded_posPart_sub_of_dominated_singleton_of_nonneg`,
    `sSup_posPart_sub_le_of_dominated_singleton_of_nonneg`,
    `isBounded_posPart_sub_of_dominated_singleton_abs`,
    `collectiveDomination_lp_two_counterexample`, `not_collectiveDomination_unrestricted`.
  - `\label{LW-Domi}` (`main.tex:536-562`):
    `IsDominatedBy.isBounded_of_isBounded`, `IsDominatedBy.isCollectivelyLwc`,
    `IsDominatedBy.isCollectivelyMwc`.

## Formalization Notes

- `Proposition \ref{collective domination}` (`main.tex:478-488`) omits the hypothesis `A ⊆ E_+`
  (present in `[AB2006, Lemma 5.12]`): `not_collectiveDomination_unrestricted` refutes the
  unrestricted statement, while `isBounded_posPart_sub_of_dominated_singleton_of_nonneg` proves
  the sharp repair under `A ⊆ {x : E | 0 ≤ x}`.
- The Mwc half of `Corollary \ref{CLW-MW-are-CWC}` (`main.tex:390-401`) is refuted separately and
  omitted here.
-/

public section

namespace Papers.arxiv_2407_10455

open Bornology Filter LatticeOrderedAddCommGroup Metric PaperLib Set Topology
open scoped ENNReal

/-! ### Internal Helpers -/

section InternalHelpers

private lemma opNorm_le_of_forall_closedBall_le {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ Metric.closedBall (0 : X) 1, ‖T x‖ ≤ c) : ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound T hc fun x ↦ ?_
  by_cases hx0 : ‖x‖ = 0
  · have hTx0 : ‖T x‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      obtain ⟨n, hn⟩ := exists_nat_gt (c / ε)
      have hn_pos : (0 : ℝ) < n := (div_nonneg hc hε.le).trans_lt hn
      have hnx : ((n : ℝ) • x) ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, hx0, mul_zero]
        exact zero_le_one
      have hle : (n : ℝ) * ‖T x‖ ≤ c := by
        have := h ((n : ℝ) • x) hnx
        rwa [map_smul, norm_smul, Real.norm_natCast] at this
      have hdiv : ‖T x‖ ≤ c / n := (le_div_iff₀' hn_pos).mpr hle
      have hlt : c / n < ε := (div_lt_iff₀ hn_pos).mpr
        ((div_lt_iff₀ hε).mp hn |>.trans_eq (mul_comm _ _))
      linarith
    rw [hTx0, hx0, mul_zero]
  · have hxn : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hx1 : (‖x‖⁻¹ • x) ∈ Metric.closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
    have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ c := h (‖x‖⁻¹ • x) hx1
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hxn] at hle
    simpa [mul_comm] using hle

private lemma solidClosure_closedBall_eq {E : Type*}
    [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] :
    LatticeOrderedAddCommGroup.solidClosure (Metric.closedBall (0 : E) 1) =
      Metric.closedBall (0 : E) 1 := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, le_rfl⟩⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  exact (HasSolidNorm.solid hxy).trans hx

private lemma isBounded_image_dualOpCodom_iff {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (𝒯 : Set (X →L[ℝ] F)) :
    Bornology.IsBounded (dualOpCodom '' 𝒯) ↔ Bornology.IsBounded 𝒯 := by
  simp only [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun T hT ↦ (norm_dualOpCodom T).symm.trans_le (hC _ ⟨T, hT, rfl⟩)⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, by rintro _ ⟨T, hT, rfl⟩; exact (norm_dualOpCodom T).trans_le (hC T hT)⟩

private lemma isBounded_image_dualOpDom_iff {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒯 : Set (E →L[ℝ] Y)) :
    Bornology.IsBounded (dualOpDom '' 𝒯) ↔ Bornology.IsBounded 𝒯 := by
  simp only [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun T hT ↦ (norm_dualOpDom T).symm.trans_le (hC _ ⟨T, hT, rfl⟩)⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, by rintro _ ⟨T, hT, rfl⟩; exact (norm_dualOpDom T).trans_le (hC T hT)⟩

private lemma riesz_split_le_add_self {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {d a b : G} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : d ≤ a + b) :
    0 ≤ d ⊓ a ∧ d ⊓ a ≤ a ∧ 0 ≤ d - d ⊓ a ∧ d - d ⊓ a ≤ b ∧ d = d ⊓ a + (d - d ⊓ a) := by
  refine ⟨le_inf hd ha, inf_le_right, sub_nonneg.mpr inf_le_left, ?_, (add_sub_cancel _ _).symm⟩
  rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg]
  exact sup_le hb (sub_le_iff_le_add'.mpr hle)

private lemma opNorm_le_of_isPositiveLinearMap_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : IsPositiveLinearMap S) (hT : IsPositiveLinearMap T)
    (hST : IsOpLe S T) :
    ‖S‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound S (norm_nonneg T) fun x ↦ ?_
  have h1 : |S x| ≤ S |x| := abs_apply_le_of_isPositiveLinearMap hS x
  have h2 : S |x| ≤ T |x| := isOpLe_iff.mp hST (abs_nonneg x)
  have hT0 : 0 ≤ T |x| := hT (abs_nonneg x)
  have h3 : |S x| ≤ |T (|x|)| := (h1.trans h2).trans_eq (abs_of_nonneg hT0).symm
  calc ‖S x‖ ≤ ‖T |x|‖ := HasSolidNorm.solid h3
    _ ≤ ‖T‖ * ‖|x|‖ := T.le_opNorm |x|
    _ = ‖T‖ * ‖x‖ := by rw [norm_abs_eq_norm]

end InternalHelpers

/-! ### Section 1: Duality Between Collectively Lwc and Collectively Mwc Sets -/

section Duality

/-- **Collective Meyer–Nieberg duality (Lwc/Mwc)**: a set `𝒯 : Set (X →L[ℝ] F)` into a real
Banach lattice `F` is collectively L-weakly compact iff `{dualOpCodom T | T ∈ 𝒯}` is
collectively M-weakly compact. -/
theorem isCollectivelyLwc_iff_dualOpCodom_isCollectivelyMwc {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (𝒯 : Set (X →L[ℝ] F)) :
    IsCollectivelyLwc 𝒯 ↔ IsCollectivelyMwc (dualOpCodom '' 𝒯) := by
  rcases 𝒯.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
  · constructor
    · intro _
      rw [image_empty, isCollectivelyMwc_iff]
      exact ⟨Bornology.isBounded_empty, fun _ _ _ _ _ ↦ ⟨0, fun _ _ _ h ↦ h.elim⟩⟩
    · intro _
      rw [isCollectivelyLwc_iff, isLwcBoundedSet_iff, pooledUnitBallImage_empty]
      exact ⟨Bornology.isBounded_empty, NormedSpace.isLwcSet_empty⟩
  · have hAne : (pooledUnitBallImage 𝒯).Nonempty :=
      ⟨0, mem_pooledUnitBallImage_iff.mpr ⟨T₀, hT₀, 0, mem_closedBall_self zero_le_one,
        T₀.map_zero⟩⟩
    have hBne : (Metric.closedBall (0 : OrderedDual F) 1).Nonempty :=
      ⟨0, mem_closedBall_self zero_le_one⟩
    have hBbdd : Bornology.IsBounded (Metric.closedBall (0 : OrderedDual F) 1) :=
      Metric.isBounded_closedBall
    rw [isCollectivelyLwc_iff, isLwcBoundedSet_iff, isBounded_pooledUnitBallImage_iff,
      isCollectivelyMwc_iff_closedBall, isBounded_image_dualOpCodom_iff]
    refine and_congr_right fun hbdd ↦ ?_
    have hAbdd : Bornology.IsBounded (pooledUnitBallImage 𝒯) :=
      isBounded_pooledUnitBallImage_iff.mpr hbdd
    have hbd := NormedSpace.burkinshaw_dodds hAne hAbdd hBne hBbdd
    have hlhs :
        NormedSpace.IsLwcSet (pooledUnitBallImage 𝒯) ↔
          (∀ a : ℕ → F, (∀ n, a n ∈ solidClosure (pooledUnitBallImage 𝒯)) →
            (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ f ∈ Metric.closedBall (0 : OrderedDual F) 1,
              |OrderedDual.ofOrderedDual f (a n)| < ε) := by
      rw [NormedSpace.isLwcSet_iff]
      constructor
      · intro h a ha hdisj ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h a ha hdisj) ε hε
        refine ⟨N, fun n hn f hf ↦ ?_⟩
        have hNn := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hNn
        have hfnorm : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
        calc |OrderedDual.ofOrderedDual f (a n)|
            ≤ ‖OrderedDual.ofOrderedDual f‖ * ‖a n‖ :=
              (Real.norm_eq_abs _).symm.trans_le ((OrderedDual.ofOrderedDual f).le_opNorm (a n))
          _ = ‖f‖ * ‖a n‖ := by rw [OrderedDual.norm_ofOrderedDual]
          _ ≤ 1 * ‖a n‖ := mul_le_mul_of_nonneg_right hfnorm (norm_nonneg _)
          _ = ‖a n‖ := one_mul _
          _ < ε := hNn
      · intro h a ha hdisj
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := h a ha hdisj ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        by_cases han0 : ‖a n‖ = 0
        · simpa [han0] using hε
        · obtain ⟨g, hg1, hgan⟩ := exists_dual_vector ℝ (a n) han0
          let f : OrderedDual F := OrderedDual.toOrderedDual g
          have hfB : f ∈ Metric.closedBall (0 : OrderedDual F) 1 := by
            rw [mem_closedBall_zero_iff, OrderedDual.norm_toOrderedDual, hg1]
          have hlt := hN n hn f hfB
          have heval : |OrderedDual.ofOrderedDual f (a n)| = ‖a n‖ := by
            simp only [f, OrderedDual.ofOrderedDual_toOrderedDual, hgan, RCLike.ofReal_real_eq_id,
              id_eq, abs_of_nonneg (norm_nonneg _)]
          rwa [heval] at hlt
    have hrhs :
        (∀ f : ℕ → OrderedDual F,
            (∀ n, f n ∈ solidClosure (Metric.closedBall (0 : OrderedDual F) 1)) →
            (∀ m n, m ≠ n → VectorLattice.Disjoint (f m) (f n)) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ y ∈ pooledUnitBallImage 𝒯,
              |OrderedDual.ofOrderedDual (f n) y| < ε) ↔
          (∀ f : ℕ → OrderedDual F, (∀ n, f n ∈ Metric.closedBall (0 : OrderedDual F) 1) →
            (∀ m n, m ≠ n → VectorLattice.Disjoint (f m) (f n)) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ T' ∈ dualOpCodom '' 𝒯, ‖T' (f n)‖ < ε) := by
      simp_rw [solidClosure_closedBall_eq]
      constructor
      · intro h f hf hdisj ε hε
        obtain ⟨N, hN⟩ := h f hf hdisj (ε / 2) (half_pos hε)
        refine ⟨N, fun n hn T' hT' ↦ ?_⟩
        obtain ⟨T, hT, rfl⟩ := hT'
        have hle : ‖dualOpCodom T (f n)‖ ≤ ε / 2 := by
          refine opNorm_le_of_forall_closedBall_le (half_pos hε).le fun x hx ↦ ?_
          have hmem : T x ∈ pooledUnitBallImage 𝒯 :=
            mem_pooledUnitBallImage_iff.mpr ⟨T, hT, x, hx, rfl⟩
          have hlt := hN n hn (T x) hmem
          simpa only [dualOpCodom_apply, Real.norm_eq_abs] using hlt.le
        exact hle.trans_lt (half_lt_self hε)
      · intro h f hf hdisj ε hε
        obtain ⟨N, hN⟩ := h f hf hdisj ε hε
        refine ⟨N, fun n hn y hy ↦ ?_⟩
        obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
        have hTfn := hN n hn (dualOpCodom T) ⟨T, hT, rfl⟩
        calc |OrderedDual.ofOrderedDual (f n) (T x)|
            = ‖dualOpCodom T (f n) x‖ := by rw [dualOpCodom_apply, Real.norm_eq_abs]
          _ ≤ ‖dualOpCodom T (f n)‖ * ‖x‖ := (dualOpCodom T (f n)).le_opNorm x
          _ ≤ ‖dualOpCodom T (f n)‖ * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
          _ = ‖dualOpCodom T (f n)‖ := mul_one _
          _ < ε := hTfn
    exact hlhs.trans (hbd.trans hrhs)

/-- **Collective Meyer–Nieberg duality (Mwc/Lwc)**: a set `𝒯 : Set (E →L[ℝ] Y)` on a real Banach
lattice `E` is collectively M-weakly compact iff `{dualOpDom T | T ∈ 𝒯}` is collectively L-weakly
compact. -/
theorem isCollectivelyMwc_iff_dualOpDom_isCollectivelyLwc {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (𝒯 : Set (E →L[ℝ] Y)) :
    IsCollectivelyMwc 𝒯 ↔ IsCollectivelyLwc (dualOpDom '' 𝒯) := by
  rcases 𝒯.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
  · constructor
    · intro _
      rw [image_empty, isCollectivelyLwc_iff, isLwcBoundedSet_iff, pooledUnitBallImage_empty]
      exact ⟨Bornology.isBounded_empty, NormedSpace.isLwcSet_empty⟩
    · intro _
      rw [isCollectivelyMwc_iff]
      exact ⟨Bornology.isBounded_empty, fun _ _ _ _ _ ↦ ⟨0, fun _ _ _ h ↦ h.elim⟩⟩
  · have hAne : (Metric.closedBall (0 : E) 1).Nonempty :=
      ⟨0, mem_closedBall_self zero_le_one⟩
    have hAbdd : Bornology.IsBounded (Metric.closedBall (0 : E) 1) := Metric.isBounded_closedBall
    have hBne : (pooledUnitBallImage (dualOpDom '' 𝒯)).Nonempty :=
      ⟨0, mem_pooledUnitBallImage_iff.mpr
        ⟨dualOpDom T₀, ⟨T₀, hT₀, rfl⟩, 0, mem_closedBall_self zero_le_one,
          (dualOpDom T₀).map_zero⟩⟩
    rw [isCollectivelyMwc_iff_closedBall, isCollectivelyLwc_iff, isLwcBoundedSet_iff,
      isBounded_pooledUnitBallImage_iff, isBounded_image_dualOpDom_iff]
    refine and_congr_right fun hbdd ↦ ?_
    have hBbdd : Bornology.IsBounded (pooledUnitBallImage (dualOpDom '' 𝒯)) :=
      isBounded_pooledUnitBallImage_iff.mpr ((isBounded_image_dualOpDom_iff 𝒯).mpr hbdd)
    have hbd := NormedSpace.burkinshaw_dodds hAne hAbdd hBne hBbdd
    have hlhs :
        (∀ x : ℕ → E, (∀ n, x n ∈ Metric.closedBall (0 : E) 1) →
            (∀ m n, m ≠ n → VectorLattice.Disjoint (x m) (x n)) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ T ∈ 𝒯, ‖T (x n)‖ < ε) ↔
          (∀ a : ℕ → E, (∀ n, a n ∈ solidClosure (Metric.closedBall (0 : E) 1)) →
            (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ φ ∈ pooledUnitBallImage (dualOpDom '' 𝒯),
              |OrderedDual.ofOrderedDual φ (a n)| < ε) := by
      simp_rw [solidClosure_closedBall_eq]
      constructor
      · intro h x hx hdisj ε hε
        obtain ⟨N, hN⟩ := h x hx hdisj ε hε
        refine ⟨N, fun n hn φ hφ ↦ ?_⟩
        obtain ⟨T', ⟨T, hT, rfl⟩, g, hg, rfl⟩ := mem_pooledUnitBallImage_iff.mp hφ
        calc |OrderedDual.ofOrderedDual (dualOpDom T g) (x n)|
            = ‖g (T (x n))‖ := by rw [dualOpDom_apply, Real.norm_eq_abs]
          _ ≤ ‖g‖ * ‖T (x n)‖ := g.le_opNorm (T (x n))
          _ ≤ 1 * ‖T (x n)‖ :=
            mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hg) (norm_nonneg _)
          _ = ‖T (x n)‖ := one_mul _
          _ < ε := hN n hn T hT
      · intro h x hx hdisj ε hε
        obtain ⟨N, hN⟩ := h x hx hdisj (ε / 2) (half_pos hε)
        refine ⟨N, fun n hn T hT ↦ ?_⟩
        by_cases hTxn : ‖T (x n)‖ = 0
        · simpa [hTxn] using hε
        · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ (T (x n)) hTxn
          have hmem : dualOpDom T g ∈ pooledUnitBallImage (dualOpDom '' 𝒯) :=
            mem_pooledUnitBallImage_iff.mpr
              ⟨dualOpDom T, ⟨T, hT, rfl⟩, g, by rw [mem_closedBall_zero_iff, hg1], rfl⟩
          have hlt := hN n hn (dualOpDom T g) hmem
          have heval : |OrderedDual.ofOrderedDual (dualOpDom T g) (x n)| = ‖T (x n)‖ := by
            rw [dualOpDom_apply, hgx, RCLike.ofReal_real_eq_id, id_eq,
              abs_of_nonneg (norm_nonneg _)]
          rw [heval] at hlt
          exact hlt.trans (half_lt_self hε)
    have hrhs :
        (∀ φ : ℕ → OrderedDual E,
            (∀ n, φ n ∈ solidClosure (pooledUnitBallImage (dualOpDom '' 𝒯))) →
            (∀ m n, m ≠ n → VectorLattice.Disjoint (φ m) (φ n)) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Metric.closedBall (0 : E) 1,
              |OrderedDual.ofOrderedDual (φ n) x| < ε) ↔
          NormedSpace.IsLwcSet (pooledUnitBallImage (dualOpDom '' 𝒯)) := by
      rw [NormedSpace.isLwcSet_iff]
      constructor
      · intro h φ hφ hdisj
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := h φ hφ hdisj (ε / 2) (half_pos hε)
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        have hle : ‖OrderedDual.ofOrderedDual (φ n)‖ ≤ ε / 2 := by
          refine opNorm_le_of_forall_closedBall_le (half_pos hε).le fun x hx ↦ ?_
          have hlt := hN n hn x hx
          simpa only [Real.norm_eq_abs] using hlt.le
        rw [OrderedDual.norm_ofOrderedDual] at hle
        exact hle.trans_lt (half_lt_self hε)
      · intro h φ hφ hdisj ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h φ hφ hdisj) ε hε
        refine ⟨N, fun n hn x hx ↦ ?_⟩
        have hNn := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hNn
        calc |OrderedDual.ofOrderedDual (φ n) x|
            ≤ ‖OrderedDual.ofOrderedDual (φ n)‖ * ‖x‖ :=
              (Real.norm_eq_abs _).symm.trans_le ((OrderedDual.ofOrderedDual (φ n)).le_opNorm x)
          _ = ‖φ n‖ * ‖x‖ := by rw [OrderedDual.norm_ofOrderedDual]
          _ ≤ ‖φ n‖ * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
          _ = ‖φ n‖ := mul_one _
          _ < ε := hNn
    exact hlhs.trans (hbd.trans hrhs)

/-- Every collectively L-weakly compact set of operators into a real Banach lattice is collectively
weakly compact. -/
theorem IsCollectivelyLwc.isCollectivelyWeaklyCompact {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : IsCollectivelyLwc 𝒯) :
    IsCollectivelyWeaklyCompact 𝒯 := by
  rw [isCollectivelyLwc_iff, isLwcBoundedSet_iff] at h𝒯
  rw [isCollectivelyWeaklyCompact_iff, isRelWeaklyCompactSet_iff]
  exact h𝒯.2.isCompact_closure_toWeakSpace_of_isBounded h𝒯.1

end Duality

/-! ### Section 2: Collectively Lwc and Collectively Almost Limited Sets -/

section AlmostLimitedBridge

/-- Every collectively L-weakly compact set of operators is collectively almost limited. -/
theorem IsCollectivelyLwc.isCollectivelyAlmostLimited {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : IsCollectivelyLwc 𝒯) :
    IsCollectivelyAlmostLimited 𝒯 := by
  have hMwc := (isCollectivelyLwc_iff_dualOpCodom_isCollectivelyMwc 𝒯).mp h𝒯
  rw [isCollectivelyMwc_iff] at hMwc
  rw [isCollectivelyAlmostLimited_iff, isAlmostLimitedSet_iff]
  refine ⟨(isCollectivelyLwc_iff.mp h𝒯).isBounded, fun f hf_wstar hf_disj ε hε ↦ ?_⟩
  have hf_pt_bdd : ∀ y : F, ∃ C : ℝ, ∀ n : ℕ, ‖OrderedDual.ofOrderedDual (f n) y‖ ≤ C := by
    intro y
    exact (Metric.isBounded_range_of_tendsto _ (hf_wstar y)).exists_norm_le.imp
      fun C hC n ↦ hC _ ⟨n, rfl⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hf_pt_bdd
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [← OrderedDual.norm_ofOrderedDual]
    exact hC n
  obtain ⟨N, hN⟩ := hMwc.2 f hf_bdd hf_disj ε hε
  refine ⟨N, fun n hn y hy ↦ ?_⟩
  obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
  have hTfn := hN n hn (dualOpCodom T) ⟨T, hT, rfl⟩
  calc |OrderedDual.ofOrderedDual (f n) (T x)|
      = ‖dualOpCodom T (f n) x‖ := by rw [dualOpCodom_apply, Real.norm_eq_abs]
    _ ≤ ‖dualOpCodom T (f n)‖ * ‖x‖ := (dualOpCodom T (f n)).le_opNorm x
    _ ≤ ‖dualOpCodom T (f n)‖ * 1 :=
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
    _ = ‖dualOpCodom T (f n)‖ := mul_one _
    _ < ε := hTfn

/-- **Chen–Chen–Ji**: in a real Banach lattice with order-continuous norm, every almost limited
set is a bounded L-weakly compact set. -/
theorem IsAlmostLimitedSet.isLwcSet_of_hasOrderContinuousNorm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F]
    {A : Set F} (hA : IsAlmostLimitedSet A) :
    IsLwcBoundedSet A := by
  rw [isLwcBoundedSet_iff]
  refine ⟨hA.isBounded, NormedSpace.isLwcSet_iff_nonneg.mpr fun d hd0 hdA hd_disj ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  have hstep : ∀ N : ℕ, ∃ k > N, δ ≤ ‖d k‖ := fun N ↦ by
    obtain ⟨k, hk, hdk⟩ := Filter.frequently_atTop.mp hfreq (N + 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdk
    exact ⟨k, by omega, hdk⟩
  choose nxt hnxt_gt hnxt_norm using hstep
  let pre : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ nxt prev
  let φ : ℕ → ℕ := fun n ↦ nxt (pre n)
  have hpre_succ : ∀ n, pre (n + 1) = φ n := fun _ ↦ rfl
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp [φ]; rw [hpre_succ]; exact hnxt_gt (φ n)
  choose x hxA hdx using fun n ↦ hdA (φ n)
  let u : ℕ → F := fun n ↦ d (φ n) ⊓ (x n)⁺
  let v : ℕ → F := fun n ↦ d (φ n) - u n
  have hsplit : ∀ n, 0 ≤ u n ∧ u n ≤ (x n)⁺ ∧ 0 ≤ v n ∧ v n ≤ (x n)⁻ ∧
      d (φ n) = u n + v n := fun n ↦ by
    have hle : d (φ n) ≤ (x n)⁺ + (x n)⁻ := by
      rw [posPart_add_negPart]
      exact (abs_of_nonneg (hd0 (φ n))).symm.trans_le (hdx n)
    exact riesz_split_le_add_self (hd0 (φ n)) (posPart_nonneg _) (negPart_nonneg _) hle
  let w : ℕ → F := fun n ↦ if δ / 2 ≤ ‖u n‖ then u n else v n
  let y : ℕ → F := fun n ↦ if δ / 2 ≤ ‖u n‖ then (x n)⁺ else (x n)⁻
  let z : ℕ → F := fun n ↦ if δ / 2 ≤ ‖u n‖ then (x n)⁻ else (x n)⁺
  let sgn : ℕ → ℝ := fun n ↦ if δ / 2 ≤ ‖u n‖ then 1 else -1
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by
    dsimp [w]; split_ifs
    · exact (hsplit n).1
    · exact (hsplit n).2.2.1
  have hwy : ∀ n, w n ≤ y n := fun n ↦ by
    dsimp [w, y]; split_ifs
    · exact (hsplit n).2.1
    · exact (hsplit n).2.2.2.1
  have hwd : ∀ n, w n ≤ d (φ n) := fun n ↦ by
    dsimp [w]; split_ifs
    · exact inf_le_left
    · exact sub_le_self _ (hsplit n).1
  have hw_norm : ∀ n, δ / 2 ≤ ‖w n‖ := fun n ↦ by
    dsimp [w]
    split_ifs with hu
    · exact hu
    · have htri : δ ≤ ‖u n‖ + ‖v n‖ := by
        calc δ ≤ ‖d (φ n)‖ := hnxt_norm (pre n)
          _ = ‖u n + v n‖ := congrArg norm (hsplit n).2.2.2.2
          _ ≤ ‖u n‖ + ‖v n‖ := norm_add_le _ _
      linarith
  have hyz : ∀ n, y n ⊓ z n = 0 := fun n ↦ by
    dsimp [y, z]; split_ifs
    · exact posPart_inf_negPart_eq_zero (x n)
    · rw [inf_comm]; exact posPart_inf_negPart_eq_zero (x n)
  have hx_eq : ∀ n, x n = sgn n • (y n - z n) := fun n ↦ by
    dsimp [y, z, sgn]; split_ifs
    · rw [one_smul, posPart_sub_negPart]
    · rw [neg_one_smul, neg_sub, posPart_sub_negPart]
  have hsgn : ∀ n, |sgn n| = 1 := fun n ↦ by
    dsimp [sgn]; split_ifs <;> norm_num
  have hw_inf : Pairwise (fun m n ↦ w m ⊓ w n = 0) := fun m n hmn ↦ by
    refine le_antisymm ?_ (le_inf (hw0 m) (hw0 n))
    have hdisj_mn : d (φ m) ⊓ d (φ n) = 0 :=
      (VectorLattice.disjoint_iff_of_nonneg (hd0 (φ m)) (hd0 (φ n))).mp
        (hd_disj (φ m) (φ n) (hφ_strict.injective.ne hmn))
    calc w m ⊓ w n ≤ d (φ m) ⊓ d (φ n) := inf_le_inf (hwd m) (hwd n)
      _ = 0 := hdisj_mn
  have hw_vdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (w m) (w n) := fun m n hmn ↦
    (VectorLattice.disjoint_iff_of_nonneg (hw0 m) (hw0 n)).mpr (hw_inf hmn)
  have hg_ex : ∀ n, ∃ g : StrongDual ℝ F, ‖g‖ = 1 ∧ g (w n) = ‖w n‖ := fun n ↦
    exists_dual_vector ℝ (w n) (by linarith [hw_norm n])
  choose g hg1 hgw using hg_ex
  let h : ℕ → OrderedDual F := fun n ↦ |OrderedDual.toOrderedDual (g n)|
  have hh0 : ∀ n, 0 ≤ h n := fun n ↦ abs_nonneg _
  have hh1 : ∀ n, ‖h n‖ = 1 := fun n ↦ by
    dsimp [h]
    rw [norm_abs_eq_norm, OrderedDual.norm_toOrderedDual, hg1 n]
  have hhw : ∀ n, δ / 2 ≤ OrderedDual.ofOrderedDual (h n) (w n) := fun n ↦ by
    have hle := OrderedDual.abs_apply_le_abs_apply (OrderedDual.toOrderedDual (g n)) (w n)
    rw [OrderedDual.ofOrderedDual_toOrderedDual, hgw n, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (hw0 n)] at hle
    exact (hw_norm n).trans hle
  let f : ℕ → OrderedDual F := fun n ↦ OrderedDual.truncProj (w n) (hw0 n) (h n) (hh0 n)
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ OrderedDual.truncProj_nonneg _ _ _ _
  have hf_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (f m) (f n) := fun m n hmn ↦
    OrderedDual.disjoint_truncProj_of_disjoint (hw0 m) (hw0 n) (hw_vdisj m n hmn)
      (h m) (h n) (hh0 m) (hh0 n)
  have hf_wstar_nonneg : ∀ a : F, 0 ≤ a →
      Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) a) atTop (𝓝 0) := by
    intro a ha
    have hbp_lim : Tendsto (fun n ↦ ‖BanachLattice.principalBandProj (hw0 n) a‖) atTop (𝓝 0) :=
      (BanachLattice.tendsto_principalBandProj_of_pairwise_inf_eq_zero hw0 hw_inf a).norm.trans
        (by simp)
    refine squeeze_zero (fun n ↦ OrderedDual.nonneg_iff.mp (hf0 n) a ha) (fun n ↦ ?_) hbp_lim
    have hmono : Monotone (fun k : ℕ ↦ OrderedDual.ofOrderedDual (h n) (a ⊓ k • w n)) := by
      intro j k hjk
      have hle : a ⊓ j • w n ≤ a ⊓ k • w n :=
        inf_le_inf_left a (nsmul_le_nsmul_left (hw0 n) hjk)
      have hsub := OrderedDual.nonneg_iff.mp (hh0 n) _ (sub_nonneg.mpr hle)
      rw [map_sub] at hsub
      linarith
    have hlim : Tendsto (fun k : ℕ ↦ OrderedDual.ofOrderedDual (h n) (a ⊓ k • w n)) atTop
        (𝓝 (OrderedDual.ofOrderedDual (h n) (BanachLattice.principalBandProj (hw0 n) a))) :=
      ((OrderedDual.ofOrderedDual (h n)).continuous.tendsto _).comp
        (BanachLattice.tendsto_principalBandProj_of_nonneg (hw0 n) ha)
    have hlub := isLUB_of_tendsto_atTop hmono hlim
    have hfn_le : OrderedDual.ofOrderedDual (f n) a ≤
        OrderedDual.ofOrderedDual (h n) (BanachLattice.principalBandProj (hw0 n) a) := by
      dsimp [f]
      rw [OrderedDual.truncProj_apply_of_nonneg (w n) (hw0 n) (h n) (hh0 n) ha]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      exact hlub.1 ⟨k, rfl⟩
    calc OrderedDual.ofOrderedDual (f n) a
        ≤ OrderedDual.ofOrderedDual (h n) (BanachLattice.principalBandProj (hw0 n) a) := hfn_le
      _ ≤ ‖OrderedDual.ofOrderedDual (h n) (BanachLattice.principalBandProj (hw0 n) a)‖ :=
        Real.le_norm_self _
      _ ≤ ‖OrderedDual.ofOrderedDual (h n)‖ * ‖BanachLattice.principalBandProj (hw0 n) a‖ :=
        (OrderedDual.ofOrderedDual (h n)).le_opNorm _
      _ = ‖BanachLattice.principalBandProj (hw0 n) a‖ := by
        rw [OrderedDual.norm_ofOrderedDual, hh1 n, one_mul]
  have hf_wstar : ∀ a : F, Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) a) atTop (𝓝 0) := by
    intro a
    have hsub : (fun n ↦ OrderedDual.ofOrderedDual (f n) a) =
        fun n ↦ OrderedDual.ofOrderedDual (f n) a⁺ - OrderedDual.ofOrderedDual (f n) a⁻ := by
      ext n
      rw [← map_sub, posPart_sub_negPart]
    rw [hsub]
    simpa using (hf_wstar_nonneg a⁺ (posPart_nonneg a)).sub
      (hf_wstar_nonneg a⁻ (negPart_nonneg a))
  obtain ⟨N, hN⟩ := (isAlmostLimitedSet_iff.mp hA).2 f hf_wstar hf_disj (δ / 2) (half_pos hδ)
  have hlt := hN N le_rfl (x N) (hxA N)
  have hfy : δ / 2 ≤ OrderedDual.ofOrderedDual (f N) (y N) := by
    have hle : OrderedDual.ofOrderedDual (f N) (w N) ≤ OrderedDual.ofOrderedDual (f N) (y N) := by
      have hsub := OrderedDual.nonneg_iff.mp (hf0 N) _ (sub_nonneg.mpr (hwy N))
      rw [map_sub] at hsub
      linarith
    have hself : OrderedDual.ofOrderedDual (f N) (w N) = OrderedDual.ofOrderedDual (h N) (w N) :=
      OrderedDual.truncProj_self (w N) (hw0 N) (h N) (hh0 N)
    linarith [hhw N]
  have hfz : OrderedDual.ofOrderedDual (f N) (z N) = 0 := by
    have hz0 : 0 ≤ z N := by
      dsimp [z]; split_ifs
      · exact negPart_nonneg _
      · exact posPart_nonneg _
    have hzw : z N ⊓ w N = 0 := by
      refine le_antisymm ?_ (le_inf hz0 (hw0 N))
      calc z N ⊓ w N ≤ z N ⊓ y N := inf_le_inf_left _ (hwy N)
        _ = y N ⊓ z N := inf_comm _ _
        _ = 0 := hyz N
    dsimp [f]
    rw [OrderedDual.truncProj_apply_of_nonneg (w N) (hw0 N) (h N) (hh0 N) hz0]
    have hconst : (fun k : ℕ ↦ OrderedDual.ofOrderedDual (h N) (z N ⊓ k • w N)) = fun _ ↦ 0 := by
      ext k
      rw [BanachLattice.inf_nsmul_eq_zero hz0 (hw0 N) hzw k, map_zero]
    rw [hconst, range_const, csSup_singleton]
  have hfx_ge : δ / 2 ≤ |OrderedDual.ofOrderedDual (f N) (x N)| := by
    rw [hx_eq N, map_smul, map_sub, hfz, sub_zero, smul_eq_mul, abs_mul, hsgn N, one_mul,
      abs_of_nonneg (OrderedDual.nonneg_iff.mp (hf0 N) _ (by
        dsimp [y]; split_ifs
        · exact posPart_nonneg _
        · exact negPart_nonneg _))]
    exact hfy
  linarith

/-- If `F` has order-continuous norm, then every collectively almost limited set of operators
`𝒯 : Set (X →L[ℝ] F)` is collectively L-weakly compact. -/
theorem IsCollectivelyAlmostLimited.isCollectivelyLwc {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : IsCollectivelyAlmostLimited 𝒯) :
    IsCollectivelyLwc 𝒯 := by
  rw [isCollectivelyAlmostLimited_iff] at h𝒯
  rw [isCollectivelyLwc_iff]
  exact h𝒯.isLwcSet_of_hasOrderContinuousNorm

/-- If every collectively almost limited set of endomorphisms on `F` is collectively L-weakly
compact, then `F` has order-continuous norm. -/
theorem hasOrderContinuousNorm_of_forall_isCollectivelyAlmostLimited_endo {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (h : ∀ 𝒯 : Set (F →L[ℝ] F), IsCollectivelyAlmostLimited 𝒯 → IsCollectivelyLwc 𝒯) :
    HasOrderContinuousNorm F := by
  by_contra hnot
  rw [hasOrderContinuousNorm_iff_forall_disjoint_bddAbove] at hnot
  push Not at hnot
  obtain ⟨d, hdisj, ⟨u, hdu⟩, hnot_lim⟩ := hnot
  have hu_not_mem : u ∉ NormedSpace.orderContinuousPart F := by
    intro humem
    refine hnot_lim (NormedSpace.mem_orderContinuousPart_iff.mp humem d hdisj fun n ↦ ?_)
    have h0n : 0 ≤ d n := (hdu n).1
    have hle : d n ≤ u := (hdu n).2
    have hu0 : 0 ≤ u := h0n.trans hle
    rwa [abs_of_nonneg h0n, abs_of_nonneg hu0]
  have hu_ne : ‖u‖ ≠ 0 := by
    intro hu0
    have h0 : u = 0 := norm_eq_zero.mp hu0
    exact hu_not_mem (h0 ▸ (NormedSpace.orderContinuousPart F).zero_mem)
  obtain ⟨φ, hφ1, hφu⟩ := exists_dual_vector ℝ u hu_ne
  let T : F →L[ℝ] F := φ.smulRight u
  let K : Set F := (fun c : ℝ ↦ c • u) '' Metric.closedBall (0 : ℝ) 1
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : ℝ) 1).image (continuous_id.smul continuous_const)
  have hT_sub : (T : F → F) '' Metric.closedBall 0 1 ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨φ x, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    calc ‖φ x‖ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
      _ ≤ 1 * 1 := mul_le_mul hφ1.le hx (norm_nonneg x) zero_le_one
      _ = 1 := mul_one 1
  have hT_cpt : IsCompact (_root_.closure ((T : F → F) '' Metric.closedBall 0 1)) :=
    hK_cpt.of_isClosed_subset isClosed_closure (closure_minimal hT_sub hK_cpt.isClosed)
  have hT_lim : IsAlmostLimitedOp T :=
    isAlmostLimitedOp_iff.mpr
      (isAlmostLimitedSet_of_isLimited (NormedSpace.isLimited_of_isCompact_closure ℝ hT_cpt))
  have hT_aLim : IsCollectivelyAlmostLimited ({T} : Set (F →L[ℝ] F)) :=
    (isCollectivelyAlmostLimited_singleton_iff T).mpr hT_lim
  have hT_lwc : ContinuousLinearMap.IsLwcOp T :=
    (isCollectivelyLwc_singleton_iff T).mp (h {T} hT_aLim)
  have hu_mem_img : u ∈ (T : F → F) '' Metric.closedBall 0 1 := by
    refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_ne]
    · simp only [T, ContinuousLinearMap.smulRight_apply, map_smul, hφu,
        RCLike.ofReal_real_eq_id, id_eq]
      rw [smul_smul, inv_mul_cancel₀ hu_ne, one_smul]
  have hu_mem_oc : u ∈ NormedSpace.orderContinuousPart F :=
    (ContinuousLinearMap.isLwcOp_iff.mp hT_lwc).subset_orderContinuousPart hu_mem_img
  exact hu_not_mem hu_mem_oc

/-- **Collective Chen–Chen–Ji equivalence**: for a real Banach lattice `F`, order continuity of
the norm is equivalent to every collectively almost limited set into `F` being collectively
L-weakly compact, and also to every collectively almost limited set of endomorphisms on `F` being
collectively L-weakly compact. -/
theorem ccj_collective_tfae.{u} {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    List.TFAE
      [ HasOrderContinuousNorm F,
        ∀ (X : Type u) [SeminormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
          ∀ 𝒯 : Set (X →L[ℝ] F), IsCollectivelyAlmostLimited 𝒯 → IsCollectivelyLwc 𝒯,
        ∀ 𝒯 : Set (F →L[ℝ] F), IsCollectivelyAlmostLimited 𝒯 → IsCollectivelyLwc 𝒯 ] := by
  tfae_have 1 → 2 := fun _ _ _ _ _ _ h𝒯 ↦ h𝒯.isCollectivelyLwc
  tfae_have 2 → 3 := fun h 𝒯 h𝒯 ↦ h F 𝒯 h𝒯
  tfae_have 3 → 1 := fun h ↦ hasOrderContinuousNorm_of_forall_isCollectivelyAlmostLimited_endo h
  tfae_finish

end AlmostLimitedBridge

/-! ### Section 3: Collective Domination and Positive Counterexample -/

section CollectiveDomination

/-- **Sharp domination repair under `A ⊆ E_+`**: if `𝒮 ⊆ L_+(E, F)` is dominated by `{T}`,
`A ⊆ {x : E | 0 ≤ x}`, and `T '' A` is totally bounded, then for every `ε > 0` there exists
`0 ≤ u : F` with `‖(S x - u)⁺‖ ≤ ε` for all `x ∈ A` and `S ∈ 𝒮`. -/
theorem isBounded_posPart_sub_of_dominated_singleton_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    {𝒮 : Set (E →L[ℝ] F)} {T : E →L[ℝ] F} {A : Set E}
    (hdom : IsDominatedBy 𝒮 {T}) (hAnonneg : A ⊆ {x : E | 0 ≤ x})
    (hTA : TotallyBounded (T '' A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : F, 0 ≤ u ∧ ∀ x ∈ A, ∀ S ∈ 𝒮, ‖(S x - u)⁺‖ ≤ ε := by
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp hTA ε hε
  let t₀ : Finset F := htfin.toFinset
  let u : F := ∑ y ∈ t₀, |y|
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun y _ ↦ abs_nonneg y
  refine ⟨u, hu0, fun x hxA S hS ↦ ?_⟩
  obtain ⟨T', hT', hST'⟩ := (isDominatedBy_iff.mp hdom).2.2 S hS
  have hTeq : T' = T := mem_singleton_iff.mp hT'
  rw [hTeq] at hST'
  obtain ⟨y, hy, hTy⟩ := mem_iUnion₂.mp (htcov (mem_image_of_mem T hxA))
  rw [Metric.mem_ball, dist_eq_norm] at hTy
  have hSx_le : S x ≤ T x := isOpLe_iff.mp hST' (hAnonneg hxA)
  have hy_le_u : y ≤ u :=
    (le_abs_self y).trans
      (Finset.single_le_sum (fun z _ ↦ abs_nonneg z) (htfin.mem_toFinset.mpr hy))
  have hpos_le : (S x - u)⁺ ≤ |T x - y| := by
    have hsub : S x - u ≤ T x - y := sub_le_sub hSx_le hy_le_u
    exact (sup_le_sup_right hsub 0).trans (sup_le (le_abs_self _) (abs_nonneg _))
  calc ‖(S x - u)⁺‖ ≤ ‖|T x - y|‖ :=
        norm_le_norm_of_nonneg_of_le (posPart_nonneg _) hpos_le
    _ = ‖T x - y‖ := norm_abs_eq_norm _
    _ ≤ ε := hTy.le

/-- **Supremum domination repair under `A ⊆ E_+`**: under `A ⊆ {x : E | 0 ≤ x}`,
`sSup ((fun S ↦ ‖(S x - u)⁺‖) '' 𝒮) ≤ ε` holds for all `x ∈ A`. -/
theorem sSup_posPart_sub_le_of_dominated_singleton_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    {𝒮 : Set (E →L[ℝ] F)} {T : E →L[ℝ] F} {A : Set E}
    (hdom : IsDominatedBy 𝒮 {T}) (hAnonneg : A ⊆ {x : E | 0 ≤ x})
    (hTA : TotallyBounded (T '' A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : F, 0 ≤ u ∧ ∀ x ∈ A, sSup ((fun S : E →L[ℝ] F ↦ ‖(S x - u)⁺‖) '' 𝒮) ≤ ε := by
  obtain ⟨u, hu0, hu⟩ :=
    isBounded_posPart_sub_of_dominated_singleton_of_nonneg hdom hAnonneg hTA hε
  refine ⟨u, hu0, fun x hxA ↦ Real.sSup_le ?_ hε.le⟩
  rintro _ ⟨S, hS, rfl⟩
  exact hu x hxA S hS

/-- Modulus-image domination repair: for arbitrary `A : Set E`, if `T '' (abs '' A)` is totally
bounded, then the same positive-part bound holds without `A ⊆ E_+`. -/
theorem isBounded_posPart_sub_of_dominated_singleton_abs {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    {𝒮 : Set (E →L[ℝ] F)} {T : E →L[ℝ] F} {A : Set E}
    (hdom : IsDominatedBy 𝒮 {T}) (hTA : TotallyBounded (T '' (abs '' A)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : F, 0 ≤ u ∧ ∀ x ∈ A, ∀ S ∈ 𝒮, ‖(S x - u)⁺‖ ≤ ε := by
  have hAbsNonneg : (abs '' A) ⊆ {y : E | 0 ≤ y} := by
    rintro _ ⟨x, _, rfl⟩
    exact abs_nonneg x
  obtain ⟨u, hu0, hu⟩ :=
    isBounded_posPart_sub_of_dominated_singleton_of_nonneg hdom hAbsNonneg hTA hε
  refine ⟨u, hu0, fun x hxA S hS ↦ ?_⟩
  have hSpos : IsPositiveLinearMap S := (isDominatedBy_iff.mp hdom).1 S hS
  have hSx_le : S x ≤ S |x| :=
    (le_abs_self (S x)).trans (abs_apply_le_of_isPositiveLinearMap hSpos x)
  have hpos_le : (S x - u)⁺ ≤ (S |x| - u)⁺ := sup_le_sup_right (sub_le_sub_right hSx_le u) 0
  exact (norm_le_norm_of_nonneg_of_le (posPart_nonneg _) hpos_le).trans
    (hu |x| (mem_image_of_mem abs hxA) S hS)

/-- Concrete counterexample on `E = lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2` and
`F = lp (fun _ : ℕ ↦ ℝ) 2`: taking `S(a, b) = a`, `T(a, b) = a + b`, and `x_n = (e_n, -e_n)`,
we have `IsDominatedBy {S} {T}`, bounded `A = Set.range x`, `T '' A ⊆ {0}` (hence totally
bounded), yet for every `0 ≤ u : F` there exists `x ∈ A` with `1 / 4 < ‖(S x - u)⁺‖`. -/
theorem collectiveDomination_lp_two_counterexample :
    let L2 := lp (fun _ : ℕ ↦ ℝ) 2
    let S : L2 × L2 →L[ℝ] L2 := ContinuousLinearMap.fst ℝ L2 L2
    let T : L2 × L2 →L[ℝ] L2 :=
      ContinuousLinearMap.fst ℝ L2 L2 + ContinuousLinearMap.snd ℝ L2 L2
    let A : Set (L2 × L2) :=
      Set.range fun n : ℕ ↦ (lp.single 2 n (1 : ℝ), -lp.single 2 n (1 : ℝ))
    IsDominatedBy ({S} : Set (L2 × L2 →L[ℝ] L2)) {T} ∧
      Bornology.IsBounded A ∧
      T '' A ⊆ {(0 : L2)} ∧
      ∀ u : L2, 0 ≤ u → ∃ x ∈ A, (1 / 4 : ℝ) < ‖(S x - u)⁺‖ := by
  intro L2 S T A
  have hSpos : IsPositiveLinearMap S := (isPositiveLinearMap_iff S).mpr fun ⟨a, _⟩ hab ↦ hab.1
  have hTpos : IsPositiveLinearMap T :=
    (isPositiveLinearMap_iff T).mpr fun ⟨a, b⟩ hab ↦ add_nonneg hab.1 hab.2
  have hST : IsOpLe S T := isOpLe_iff.mpr fun ⟨a, b⟩ hab ↦ by
    change a ≤ a + b
    exact le_add_of_nonneg_right hab.2
  have hdom : IsDominatedBy ({S} : Set (L2 × L2 →L[ℝ] L2)) {T} := by
    rw [isDominatedBy_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ rfl; exact hSpos
    · rintro _ rfl; exact hTpos
    · rintro _ rfl; exact ⟨T, rfl, hST⟩
  have hAbdd : Bornology.IsBounded A := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    change max ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖
      ‖-lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ ≤ 1
    rw [norm_neg, lp.norm_single (by norm_num), norm_one, max_self]
  have hTA : T '' A ⊆ {(0 : L2)} := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) +
      (-lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) = 0
    rw [add_neg_cancel]
  refine ⟨hdom, hAbdd, hTA, fun u _ ↦ ?_⟩
  have hu_summ : Summable fun n : ℕ ↦ ‖u n‖ ^ (2 : ℝ≥0∞).toReal :=
    (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hu_summ2 : Summable fun n : ℕ ↦ ‖u n‖ ^ (2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using hu_summ
  have hu_lim : Tendsto (fun n : ℕ ↦ ‖u n‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hu_summ2.tendsto_cofinite_zero
  obtain ⟨n, hn⟩ :=
    eventually_atTop.mp ((tendsto_order.mp hu_lim).2 ((1 / 2 : ℝ) ^ (2 : ℝ)) (by norm_num))
  have hun_sq : ‖u n‖ ^ (2 : ℝ) < (1 / 2 : ℝ) ^ (2 : ℝ) := hn n le_rfl
  have hun_lt : |u n| < 1 / 2 := by
    by_contra hge
    rw [not_lt] at hge
    have hpow : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ ‖u n‖ ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by simpa [Real.norm_eq_abs] using hge) (by positivity)
    linarith
  let x : L2 × L2 := (lp.single 2 n (1 : ℝ), -lp.single 2 n (1 : ℝ))
  refine ⟨x, ⟨n, rfl⟩, ?_⟩
  have hcoord : (1 / 2 : ℝ) < ((S x - u)⁺) n := by
    have hSn : (S x) n = 1 := by
      change (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) n = 1
      simp [lp.single_apply]
    have hdiff : 1 / 2 < (S x - u) n := by
      change 1 / 2 < (S x) n - u n
      linarith [(abs_lt.mp hun_lt).2]
    calc (1 / 2 : ℝ) < (S x - u) n := hdiff
      _ ≤ (S x - u) n ⊔ 0 := le_sup_left
      _ = ((S x - u)⁺) n := rfl
  have hnorm_ge : ((S x - u)⁺) n ≤ ‖(S x - u)⁺‖ := by
    have h1 := lp.norm_apply_le_norm (p := 2) (by norm_num) ((S x - u)⁺) n
    exact (Real.le_norm_self _).trans h1
  linarith

/-- **Unrestricted domination negation**: without `A ⊆ E_+`, the positive-part domination
conclusion fails even when `E` and `F` are Banach lattices, `𝒮.Nonempty`, `A` is norm-bounded,
and `T '' A` is totally bounded. -/
theorem not_collectiveDomination_unrestricted :
    ¬ (∀ (E F : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
      (𝒮 : Set (E →L[ℝ] F)) (T : E →L[ℝ] F) (A : Set E),
      𝒮.Nonempty → IsDominatedBy 𝒮 {T} → Bornology.IsBounded A → TotallyBounded (T '' A) →
      ∀ ε > 0, ∃ u : F, 0 ≤ u ∧
        ∀ x ∈ A, sSup ((fun S : E →L[ℝ] F ↦ ‖(S x - u)⁺‖) '' 𝒮) ≤ ε) := by
  intro h
  let L2 := lp (fun _ : ℕ ↦ ℝ) 2
  let S : L2 × L2 →L[ℝ] L2 := ContinuousLinearMap.fst ℝ L2 L2
  let T : L2 × L2 →L[ℝ] L2 :=
    ContinuousLinearMap.fst ℝ L2 L2 + ContinuousLinearMap.snd ℝ L2 L2
  let A : Set (L2 × L2) :=
    Set.range fun n : ℕ ↦ (lp.single 2 n (1 : ℝ), -lp.single 2 n (1 : ℝ))
  obtain ⟨hdom, hAbdd, hTA, hcex⟩ := collectiveDomination_lp_two_counterexample
  have hTAtb : TotallyBounded (T '' A) :=
    (Set.finite_singleton (0 : L2)).totallyBounded.subset hTA
  let _ : HasSolidNorm (L2 × L2) := PaperLib.Prod.instHasSolidNorm
  obtain ⟨u, hu0, hu⟩ := h (L2 × L2) L2 {S} T A (singleton_nonempty S) hdom hAbdd hTAtb
    (1 / 4 : ℝ) (by norm_num)
  obtain ⟨x, hxA, hxgt⟩ := hcex u hu0
  have hsup : sSup ((fun S' : L2 × L2 →L[ℝ] L2 ↦ ‖(S' x - u)⁺‖) '' {S}) = ‖(S x - u)⁺‖ := by
    rw [image_singleton, csSup_singleton]
  linarith [hu x hxA]

end CollectiveDomination

/-! ### Section 4: Domination for Collectively Lwc and Collectively Mwc Sets -/

section DominationLwcMwc

/-- If `𝒮` is dominated by `𝒯` and `𝒯` is uniformly norm-bounded, then `𝒮` is uniformly
norm-bounded. -/
theorem IsDominatedBy.isBounded_of_isBounded {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    {𝒮 𝒯 : Set (E →L[ℝ] F)} (hdom : IsDominatedBy 𝒮 𝒯) (h𝒯 : Bornology.IsBounded 𝒯) :
    Bornology.IsBounded 𝒮 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h𝒯
  refine isBounded_iff_forall_norm_le.mpr ⟨C, fun S hS ↦ ?_⟩
  obtain ⟨T, hT, hST⟩ := (isDominatedBy_iff.mp hdom).2.2 S hS
  have hle := opNorm_le_of_isPositiveLinearMap_le ((isDominatedBy_iff.mp hdom).1 S hS)
    ((isDominatedBy_iff.mp hdom).2.1 T hT) hST
  exact hle.trans (hC T hT)

/-- If `𝒮 ⊆ L_+(E, F)` is dominated by a collectively L-weakly compact set `𝒯 ⊆ L_+(E, F)`,
then `𝒮` is collectively L-weakly compact. -/
theorem IsDominatedBy.isCollectivelyLwc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    {𝒮 𝒯 : Set (E →L[ℝ] F)} (hdom : IsDominatedBy 𝒮 𝒯) (h𝒯 : IsCollectivelyLwc 𝒯) :
    IsCollectivelyLwc 𝒮 := by
  rw [isCollectivelyLwc_iff, isLwcBoundedSet_iff]
  refine ⟨isBounded_pooledUnitBallImage_iff.mpr (hdom.isBounded_of_isBounded h𝒯.isBounded), ?_⟩
  have hsub : pooledUnitBallImage 𝒮 ⊆
      LatticeOrderedAddCommGroup.solidClosure (pooledUnitBallImage 𝒯) := by
    intro y hy
    obtain ⟨S, hS, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
    obtain ⟨T, hT, hST⟩ := (isDominatedBy_iff.mp hdom).2.2 S hS
    have hSpos : IsPositiveLinearMap S := (isDominatedBy_iff.mp hdom).1 S hS
    have hTpos : IsPositiveLinearMap T := (isDominatedBy_iff.mp hdom).2.1 T hT
    have hmem : T |x| ∈ pooledUnitBallImage 𝒯 := by
      refine mem_pooledUnitBallImage_iff.mpr ⟨T, hT, |x|, ?_, rfl⟩
      rwa [mem_closedBall_zero_iff, norm_abs_eq_norm, ← mem_closedBall_zero_iff]
    refine ⟨T |x|, hmem, ?_⟩
    have hle : |S x| ≤ T |x| :=
      (abs_apply_le_of_isPositiveLinearMap hSpos x).trans (isOpLe_iff.mp hST (abs_nonneg x))
    exact hle.trans_eq (abs_of_nonneg (hTpos (abs_nonneg x))).symm
  exact (isCollectivelyLwc_iff.mp h𝒯).isLwcSet.solidClosure.subset hsub

/-- If `𝒮 ⊆ L_+(E, F)` is dominated by a collectively M-weakly compact set `𝒯 ⊆ L_+(E, F)`,
then `𝒮` is collectively M-weakly compact. -/
theorem IsDominatedBy.isCollectivelyMwc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    {𝒮 𝒯 : Set (E →L[ℝ] F)} (hdom : IsDominatedBy 𝒮 𝒯) (h𝒯 : IsCollectivelyMwc 𝒯) :
    IsCollectivelyMwc 𝒮 := by
  rw [isCollectivelyMwc_iff] at h𝒯 ⊢
  refine ⟨hdom.isBounded_of_isBounded h𝒯.1, fun x hxbdd hdisj ε hε ↦ ?_⟩
  let y : ℕ → E := fun n ↦ |x n|
  have hybdd : Bornology.IsBounded (Set.range y) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hxbdd
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [y]
    rw [norm_abs_eq_norm]
    exact hC (x n) (mem_range_self n)
  have hydisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (y m) (y n) := fun m n hmn ↦
    VectorLattice.disjoint_abs_left.mpr (VectorLattice.disjoint_abs_right.mpr (hdisj m n hmn))
  obtain ⟨N, hN⟩ := h𝒯.2 y hybdd hydisj ε hε
  refine ⟨N, fun n hn S hS ↦ ?_⟩
  obtain ⟨T, hT, hST⟩ := (isDominatedBy_iff.mp hdom).2.2 S hS
  have hSpos : IsPositiveLinearMap S := (isDominatedBy_iff.mp hdom).1 S hS
  have hTpos : IsPositiveLinearMap T := (isDominatedBy_iff.mp hdom).2.1 T hT
  have hle : |S (x n)| ≤ |T (y n)| := by
    have h1 : |S (x n)| ≤ S (y n) := abs_apply_le_of_isPositiveLinearMap hSpos (x n)
    have h2 : S (y n) ≤ T (y n) := isOpLe_iff.mp hST (abs_nonneg (x n))
    have hT0 : 0 ≤ T (y n) := hTpos (abs_nonneg (x n))
    exact (h1.trans h2).trans_eq (abs_of_nonneg hT0).symm
  exact (HasSolidNorm.solid hle).trans_lt (hN n hn T hT)

end DominationLwcMwc

end Papers.arxiv_2407_10455

end
