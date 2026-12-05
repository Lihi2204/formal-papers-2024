module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Position Polynomials of `T*(r, a)` and Section 5 Problems

Formalization of `T*(r, a)`, Proposition 4.3 (`prop:T*-unimodal-partial`), and Section 5 problems
(`sec:conclude`) of `arXiv:2401.05696` (*General Position Polynomials* by Vesna Iršič, Sandi
Klavžar, Gregor Rus, and James Tuite) under standard Lean axioms:

1. **The graph family `tStarGraph r a`**: on `Fin a × Fin r` with `(i, l) ~ (j, m)` iff
   `i ≠ j ∧ l ≠ m`, symmetry `tStarGraphIsoSwap`, `tStarGraph r 1 = ⊥` (`≠ ⊤` for `r ≥ 2`), and
   `tStarGraphThreeTwoIsoCycleSix : tStarGraph 3 2 ≃g cycleGraph 6`.
2. **Literal formula disproofs and exact polynomials**: `paperTStarPoly`, disproofs at `(3, 2)`,
   `(3, 3)`, and `(8, 2)` (Table 2 `r = 8`), and exact `generalPositionPoly (tStarGraph r a)`
   for all `(r, a)`.
3. **Proposition 4.3 disproof, non-vacuity, and sharp repair**: `not_isUnimodal_tStarGraph_8_2`,
   `prop_tStar_unimodal_nonvacuity`, `isUnimodal_tStarGraph_one`, and
   `isUnimodal_tStarGraph_two_iff` (`↔ r ≠ 8`).
4. **Section 5 problems**: `CoronaUnimodalProblem` (Problem 5.1) and the sharp `T*(r, 3)`
   unimodality classification (Problem 5.2: unimodal for `r ≤ 10` and `r ≥ 18`, non-unimodal for
   `11 ≤ r ≤ 17`).

## Main declarations

- `Papers.arxiv_2401_05696.tStarGraph`, `Papers.arxiv_2401_05696.tStarGraphIsoSwap`,
  `Papers.arxiv_2401_05696.tStarGraph_one_eq_bot`,
  `Papers.arxiv_2401_05696.tStarGraph_two_eq_bot_iff`,
  `Papers.arxiv_2401_05696.tStarGraphThreeTwoIsoCycleSix`
- `Papers.arxiv_2401_05696.paperTStarPoly`,
  `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_3_2_ne_paper`,
  `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_3_3_ne_paper`,
  `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_8_2_ne_paper`,
  `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_one`,
  `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_r_one`,
  `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_two_two`,
  `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_two`,
  `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_r_two`,
  `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_ge_three`
- `Papers.arxiv_2401_05696.not_isUnimodal_tStarGraph_8_2`,
  `Papers.arxiv_2401_05696.prop_tStar_unimodal_nonvacuity`,
  `Papers.arxiv_2401_05696.isUnimodal_tStarGraph_one`,
  `Papers.arxiv_2401_05696.isUnimodal_tStarGraph_two_iff`
- `Papers.arxiv_2401_05696.CoronaUnimodalProblem`,
  `Papers.arxiv_2401_05696.isUnimodal_tStarGraph_three_of_ge_18`,
  `Papers.arxiv_2401_05696.isUnimodal_tStarGraph_three_of_le_ten`,
  `Papers.arxiv_2401_05696.not_isUnimodal_tStarGraph_three_of_mem_11_17`

## Source correspondence

- `main.tex`:
  - Section 4 (lines 493–531): `T*(r, a)` (`tStarGraph`, line 495 `tStarGraph_one_ne_top`),
    formula in lines 496–500 (`paperTStarPoly`), Table 2 (`tab:a2-rsmall`, lines 512–528,
    refuted at `r = 3, 8`), and Proposition 4.3 (`prop:T*-unimodal-partial`, lines 502–531,
    refuted at `(8, 2)` and sharply repaired in `isUnimodal_tStarGraph_two_iff`).
  - Section 5 (`sec:conclude`, lines 534–552): Problem 5.1 (lines 540–542,
    `CoronaUnimodalProblem`) and Problem 5.2 (lines 546–550, where line 550 remarks only that
    `T*(r, 3)` is unimodal for `r ≥ 19`, "but also for some smaller values of `r`"; the complete
    `r ≤ 10`, `11 ≤ r ≤ 17`, and `r ≥ 18` classification is proved in
    `isUnimodal_tStarGraph_three_of_le_ten`, `not_isUnimodal_tStarGraph_three_of_mem_11_17`, and
    `isUnimodal_tStarGraph_three_of_ge_18`).

## Formalization Notes

- `T*(r, 1) = ⊥ ≠ K_r` (`r ≥ 2`); for `a = 2, r ≥ 3`, `d((0, l), (1, l)) = 3` refutes Table 2
  (`r ≥ 3`) and Prop. 4.3 at `(8, 2)`; for `r, a ≥ 3`, `r^i * a.choose i` overcounts
  (true count `r * a.choose i + i! * a.choose i * r.choose i`), refuting `(3, 3)` (`48 ≠ 66`).
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

/-! ### Definition and Basic Properties of `T*(r, a)` -/

section TStarDef

/-- The graph `T*(r, a)` on `Fin a × Fin r` in which `(i, l)` and `(j, m)` are adjacent iff they
lie in distinct parts (`i ≠ j`) and carry distinct labels (`l ≠ m`). -/
def tStarGraph (r a : ℕ) : SimpleGraph (Fin a × Fin r) where
  Adj u v := u.1 ≠ v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `tStarGraph`. -/
theorem tStarGraph_def (r a : ℕ) :
    tStarGraph r a =
      { Adj := fun u v : Fin a × Fin r ↦ u.1 ≠ v.1 ∧ u.2 ≠ v.2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `tStarGraph`. -/
@[simp]
theorem tStarGraph_adj {r a : ℕ} {u v : Fin a × Fin r} :
    (tStarGraph r a).Adj u v ↔ u.1 ≠ v.1 ∧ u.2 ≠ v.2 :=
  Iff.rfl

/-- Decidable adjacency for `tStarGraph`. -/
instance instDecidableRelTStarGraphAdj (r a : ℕ) : DecidableRel (tStarGraph r a).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ u.2 ≠ v.2))

/-- Swapping coordinates gives a graph isomorphism `tStarGraph r a ≃g tStarGraph a r`. -/
def tStarGraphIsoSwap (r a : ℕ) : tStarGraph r a ≃g tStarGraph a r where
  toEquiv := Equiv.prodComm (Fin a) (Fin r)
  map_rel_iff' := by intro u v; exact and_comm

/-- Forward action of `tStarGraphIsoSwap`. -/
@[simp]
theorem tStarGraphIsoSwap_apply (r a : ℕ) (u : Fin a × Fin r) :
    tStarGraphIsoSwap r a u = (u.2, u.1) := by rfl

/-- Inverse action of `tStarGraphIsoSwap`. -/
@[simp]
theorem tStarGraphIsoSwap_symm_apply (r a : ℕ) (u : Fin r × Fin a) :
    (tStarGraphIsoSwap r a).symm u = (u.2, u.1) := by rfl

/-- Symmetry of the general position polynomial of `T*(r, a)` in `(r, a)`. -/
theorem generalPositionPoly_tStarGraph_comm (r a : ℕ) :
    generalPositionPoly (tStarGraph r a) = generalPositionPoly (tStarGraph a r) :=
  Iso.generalPositionPoly_eq (tStarGraphIsoSwap r a)

/-- When `a = 1`, `T*(r, 1)` is the edgeless graph `⊥` (i.e. `r K_1`). -/
theorem tStarGraph_one_eq_bot (r : ℕ) : tStarGraph r 1 = ⊥ := by
  ext ⟨i, l⟩ ⟨j, m⟩; simp [Subsingleton.elim i j]

/-- When `r = 1`, `T*(1, a)` is also the edgeless graph `⊥`. -/
theorem tStarGraph_r_one_eq_bot (a : ℕ) : tStarGraph 1 a = ⊥ := by
  ext ⟨i, l⟩ ⟨j, m⟩; simp [Subsingleton.elim l m]

/-- `T*(r, 1) = ⊤` iff `r ≤ 1`; for `r ≥ 2`, `T*(r, 1)` is not complete. -/
theorem tStarGraph_one_eq_top_iff (r : ℕ) : tStarGraph r 1 = ⊤ ↔ r ≤ 1 := by
  refine ⟨fun h ↦ by_contra fun hgt ↦ ?_, fun hr ↦ ?_⟩
  · have hadj : (tStarGraph r 1).Adj (0, ⟨0, by omega⟩) (0, ⟨1, by omega⟩) := by rw [h]; simp
    simp at hadj
  · rw [tStarGraph_one_eq_bot]
    ext ⟨i, l⟩ ⟨j, m⟩; simp [Subsingleton.elim i j, show l = m by omega]

/-- For `2 ≤ r`, the graph `tStarGraph r 1` is not complete (`tStarGraph r 1 ≠ ⊤`). -/
theorem tStarGraph_one_ne_top {r : ℕ} (hr : 2 ≤ r) : tStarGraph r 1 ≠ ⊤ :=
  fun h ↦ absurd ((tStarGraph_one_eq_top_iff r).mp h) (by omega)

/-- `T*(r, 2)` is edgeless if and only if `r ≤ 1`. -/
theorem tStarGraph_two_eq_bot_iff (r : ℕ) : tStarGraph r 2 = ⊥ ↔ r ≤ 1 := by
  refine ⟨fun h ↦ by_contra fun hgt ↦ ?_, fun hr ↦ ?_⟩
  · have hadj : (tStarGraph r 2).Adj (0, ⟨0, by omega⟩) (1, ⟨1, by omega⟩) := by
      simp [Fin.ext_iff]
    rw [h] at hadj; exact hadj
  · ext ⟨i, l⟩ ⟨j, m⟩; simp [show l = m by omega]

private def tStar32ToCycle6 : Fin 2 × Fin 3 → Fin 6
  | (0, 0) => 0 | (1, 1) => 1 | (0, 2) => 2 | (1, 0) => 3 | (0, 1) => 4 | (1, 2) => 5

private def cycle6ToTStar32 : Fin 6 → Fin 2 × Fin 3
  | 0 => (0, 0) | 1 => (1, 1) | 2 => (0, 2) | 3 => (1, 0) | 4 => (0, 1) | 5 => (1, 2)

/-- Explicit graph isomorphism `T*(3, 2) ≃g C_6`. -/
def tStarGraphThreeTwoIsoCycleSix : tStarGraph 3 2 ≃g cycleGraph 6 where
  toFun := tStar32ToCycle6
  invFun := cycle6ToTStar32
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

end TStarDef

/-! ### Exact General Position Polynomials for `a = 1`, `r = 1`, `(2, 2)`, and `a = 2` -/

section SmallAndTwoParts

private lemma sum_Icc_smul_X_pow_coeff {a b : ℕ} (f : ℕ → ℤ) (hf : ∀ k, b < k → f k = 0)
    (k : ℕ) :
    (∑ j ∈ Finset.Icc a b, f j • Polynomial.X ^ j).coeff k = if a ≤ k then f k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul,
    mul_ite, mul_one,
    mul_zero, eq_comm (a := k), Finset.sum_ite_eq', Finset.mem_Icc]
  split_ifs <;> first | rfl | omega | exact (hf k (by omega)).symm

private lemma sum_X_pow_card_powerset {V : Type*} (A : Finset V) :
    ∑ S ∈ A.powerset, (Polynomial.X : Polynomial ℤ) ^ S.card = (1 + Polynomial.X) ^ A.card := by
  classical
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : A.powerset.filter (fun S ↦ k = S.card) = A.powersetCard k := by
    ext S; simp [Finset.mem_powersetCard, eq_comm]
  rw [h, Finset.card_powersetCard]

private lemma generalPositionPoly_bot_eq {V : Type*} [Finite V] :
    generalPositionPoly (⊥ : SimpleGraph V) = (1 + Polynomial.X) ^ Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [generalPositionPoly_eq_sum_filter, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← sum_X_pow_card_powerset]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_univ, iff_true, isGeneralPositionSet_iff_dist]
  rintro u v _ _ _ _ huv _ _ ⟨hr, _⟩
  exact absurd (SimpleGraph.reachable_bot.mp hr) huv

/-- Exact general position polynomial of `T*(r, 1)`: `ψ(T*(r, 1)) = (1 + x)^r`. -/
theorem generalPositionPoly_tStarGraph_one (r : ℕ) :
    generalPositionPoly (tStarGraph r 1) = (1 + Polynomial.X) ^ r := by
  rw [tStarGraph_one_eq_bot, generalPositionPoly_bot_eq, Nat.card_prod, Nat.card_fin,
    Nat.card_fin, one_mul]

/-- Exact general position polynomial of `T*(1, a)`: `ψ(T*(1, a)) = (1 + x)^a`. -/
theorem generalPositionPoly_tStarGraph_r_one (a : ℕ) :
    generalPositionPoly (tStarGraph 1 a) = (1 + Polynomial.X) ^ a := by
  rw [generalPositionPoly_tStarGraph_comm, generalPositionPoly_tStarGraph_one]

/-- Exact general position polynomial of `T*(2, 2)` (`2 K_2`): `ψ(T*(2, 2)) = (1 + x)^4`. -/
theorem generalPositionPoly_tStarGraph_two_two :
    generalPositionPoly (tStarGraph 2 2) = (1 + Polynomial.X) ^ 4 := by
  classical
  rw [generalPositionPoly_eq_sum_filter, ← show (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4
    by simp, ← sum_X_pow_card_powerset]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_univ, iff_true, isGeneralPositionSet_def]
  intro u v w _ _ _ huv huw hvw x y p hp hu_p hv_p hw_p
  have hlen : p.length ≤ 1 := by
    by_contra hgt
    cases p with
    | nil => simp at hgt
    | @cons x z y' hxz q =>
      cases q with
      | nil => simp at hgt
      | @cons z' w' y'' hzw q' =>
        have hnodup := hp.isPath.support_nodup
        have hxeqw : x = w' := by simp only [tStarGraph_adj] at hxz hzw; ext <;> omega
        subst hxeqw; simp at hnodup
  have hsub : ({u, v, w} : Finset (Fin 2 × Fin 2)) ⊆ p.support.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa [List.mem_toFinset]
  have h3 : ({u, v, w} : Finset (Fin 2 × Fin 2)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
  have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le p.support)
  rw [Walk.length_support, h3] at hcard; omega

private lemma exists_ne_two_fin {r : ℕ} (hr : 3 ≤ r) (l m : Fin r) :
    ∃ k : Fin r, k ≠ l ∧ k ≠ m := by
  have hcard : 0 < (Finset.univ \ {l, m} : Finset (Fin r)).card := by
    have h2 : ({l, m} : Finset (Fin r)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hk
  exact ⟨k, hk.1, hk.2⟩

private lemma exists_two_ne_fin {r : ℕ} (hr : 3 ≤ r) (l : Fin r) :
    ∃ k₁ k₂ : Fin r, k₁ ≠ l ∧ k₂ ≠ l ∧ k₁ ≠ k₂ := by
  have hcard : 2 ≤ (Finset.univ.erase l : Finset (Fin r)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨k₁, k₂, hne, rfl⟩ := Finset.card_eq_two.mp hTcard
  exact ⟨k₁, k₂, (Finset.mem_erase.mp (hTsub (by simp))).1,
    (Finset.mem_erase.mp (hTsub (by simp))).1, hne⟩

private lemma reachable_tStarGraph_two {r : ℕ} (hr : 3 ≤ r) (u v : Fin 2 × Fin r) :
    (tStarGraph r 2).Reachable u v := by
  rcases eq_or_ne u v with rfl | huv
  · exact Reachable.refl u
  · by_cases hi : u.1 = v.1
    · obtain ⟨k, hku, hkv⟩ := exists_ne_two_fin hr u.2 v.2
      have hji : u.1 ≠ 1 - u.1 := (by decide : ∀ i : Fin 2, i ≠ 1 - i) u.1
      have h1 : (tStarGraph r 2).Adj u (1 - u.1, k) := ⟨hji, hku.symm⟩
      have h2 : (tStarGraph r 2).Adj (1 - u.1, k) v := ⟨hi ▸ hji.symm, hkv⟩
      exact h1.reachable.trans h2.reachable
    · by_cases hl : u.2 = v.2
      · obtain ⟨k₁, k₂, hk1, hk2, hk12⟩ := exists_two_ne_fin hr u.2
        have h1 : (tStarGraph r 2).Adj u (v.1, k₁) := ⟨hi, hk1.symm⟩
        have h2 : (tStarGraph r 2).Adj (v.1, k₁) (u.1, k₂) := ⟨Ne.symm hi, hk12⟩
        have h3 : (tStarGraph r 2).Adj (u.1, k₂) v := ⟨hi, hl ▸ hk2⟩
        exact (h1.reachable.trans h2.reachable).trans h3.reachable
      · exact (tStarGraph_adj.mpr ⟨hi, hl⟩).reachable

private lemma dist_tStarGraph_two_same_fst {r : ℕ} (hr : 3 ≤ r) {u v : Fin 2 × Fin r}
    (h1 : u.1 = v.1) (h2 : u.2 ≠ v.2) : (tStarGraph r 2).dist u v = 2 := by
  obtain ⟨k, hku, hkv⟩ := exists_ne_two_fin hr u.2 v.2
  have hji : u.1 ≠ 1 - u.1 := (by decide : ∀ i : Fin 2, i ≠ 1 - i) u.1
  have ha : (tStarGraph r 2).Adj u (1 - u.1, k) := ⟨hji, hku.symm⟩
  have hb : (tStarGraph r 2).Adj (1 - u.1, k) v := ⟨h1 ▸ hji.symm, hkv⟩
  have hle : (tStarGraph r 2).dist u v ≤ 2 := dist_le (Walk.cons ha (Walk.cons hb Walk.nil))
  have h0 : (tStarGraph r 2).dist u v ≠ 0 := fun h ↦
    h2 (congrArg Prod.snd ((reachable_tStarGraph_two hr u v).dist_eq_zero_iff.mp h))
  have h1' : (tStarGraph r 2).dist u v ≠ 1 := fun h ↦ (dist_eq_one_iff_adj.mp h).1 h1
  omega

private lemma dist_tStarGraph_two_same_snd {r : ℕ} (hr : 3 ≤ r) {u v : Fin 2 × Fin r}
    (h1 : u.1 ≠ v.1) (h2 : u.2 = v.2) : (tStarGraph r 2).dist u v = 3 := by
  obtain ⟨k₁, k₂, hk1, hk2, hk12⟩ := exists_two_ne_fin hr u.2
  have ha : (tStarGraph r 2).Adj u (v.1, k₁) := ⟨h1, hk1.symm⟩
  have hb : (tStarGraph r 2).Adj (v.1, k₁) (u.1, k₂) := ⟨Ne.symm h1, hk12⟩
  have hc : (tStarGraph r 2).Adj (u.1, k₂) v := ⟨h1, h2 ▸ hk2⟩
  have hle : (tStarGraph r 2).dist u v ≤ 3 :=
    dist_le (Walk.cons ha (Walk.cons hb (Walk.cons hc Walk.nil)))
  have hge : 3 ≤ (tStarGraph r 2).dist u v := by
    by_contra hlt; push Not at hlt
    obtain ⟨p, hp⟩ := (reachable_tStarGraph_two hr u v).exists_walk_length_eq_dist
    rw [← hp] at hlt
    cases p with
    | nil => exact h1 rfl
    | cons h1' q =>
      cases q with
      | nil => exact h1'.2 h2
      | cons h2' q' =>
        cases q' with
        | nil =>
          exact absurd
            ((by decide : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c) _ _ _ h1'.1 h2'.1) h1
        | cons _ _ => simp only [Walk.length_cons] at hlt; omega
  omega

private lemma isGeneralPositionSet_tStarGraph_two_iff {r : ℕ} (hr : 3 ≤ r)
    {S : Finset (Fin 2 × Fin r)} (hS : 3 ≤ S.card) :
    IsGeneralPositionSet (tStarGraph r 2) (S : Set (Fin 2 × Fin r)) ↔
      (∀ u ∈ S, u.1 = 0) ∨ (∀ u ∈ S, u.1 = 1) := by
  rw [isGeneralPositionSet_iff_dist]
  refine ⟨fun hgp ↦ ?_, fun hor u v w hu hv hw huv huw hvw ⟨_, hd⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    obtain ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy1⟩⟩ := hno
    have hx1 : x.1 = 1 := (by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) x.1 hx0
    have hy0 : y.1 = 0 := (by decide : ∀ a : Fin 2, a ≠ 1 → a = 0) y.1 hy1
    have hxy : x ≠ y := fun h ↦ by subst h; simp_all
    have hcard_er : 1 ≤ ((S.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
        Finset.card_erase_of_mem hx]; omega
    obtain ⟨z, hz_er⟩ := Finset.card_pos.mp hcard_er
    have hzy : z ≠ y := (Finset.mem_erase.mp hz_er).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_er)).1
    have hz : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_er)
    have check : ∀ a b c : Fin 2 × Fin r, a ∈ S → b ∈ S → c ∈ S →
        a ≠ b → a.1 = b.1 → c.1 ≠ a.1 → False := by
      intro a b c ha hb hc hab hab1 hca1
      have hab2 : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext hab1 h)
      have hcb1 : c.1 ≠ b.1 := hab1 ▸ hca1
      have hca : a ≠ c := fun h ↦ hca1 (congrArg Prod.fst h).symm
      have hcb : b ≠ c := fun h ↦ hcb1 (congrArg Prod.fst h).symm
      by_cases hca2 : c.2 = a.2
      · have := dist_tStarGraph_two_same_snd hr hca1.symm hca2.symm
        have := dist_tStarGraph_two_same_fst hr hab1 hab2
        have := dist_eq_one_iff_adj.mpr
          (tStarGraph_adj.mpr ⟨hcb1.symm, by rw [hca2]; exact hab2.symm⟩)
        exact hgp ha hc hb hca hab hcb.symm ⟨reachable_tStarGraph_two hr a c, by omega⟩
      · by_cases hcb2 : c.2 = b.2
        · have := dist_tStarGraph_two_same_snd hr hcb1.symm hcb2.symm
          have := dist_tStarGraph_two_same_fst hr hab1.symm hab2.symm
          have := dist_eq_one_iff_adj.mpr
            (tStarGraph_adj.mpr ⟨hca1.symm, by rw [hcb2]; exact hab2⟩)
          exact hgp hb hc ha hcb hab.symm hca.symm
            ⟨reachable_tStarGraph_two hr b c, by omega⟩
        · have := dist_tStarGraph_two_same_fst hr hab1 hab2
          have := dist_eq_one_iff_adj.mpr (tStarGraph_adj.mpr ⟨hca1.symm, Ne.symm hca2⟩)
          have := dist_eq_one_iff_adj.mpr (tStarGraph_adj.mpr ⟨hcb1, hcb2⟩)
          exact hgp ha hb hc hab hca hcb ⟨reachable_tStarGraph_two hr a b, by omega⟩
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) z.1 with hz0 | hz1
    · exact check y z x hy hz hx hzy.symm (hy0.trans hz0.symm) (by rw [hx1, hy0]; decide)
    · exact check x z y hx hz hy hzx.symm (hx1.trans hz1.symm) (by rw [hy0, hx1]; decide)
  · obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ z ∈ S, z.1 = i :=
      hor.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
    have hdist : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (tStarGraph r 2).dist a b = 2 := fun a ha b hb hab ↦
      dist_tStarGraph_two_same_fst hr ((hi a ha).trans (hi b hb).symm)
        (fun h ↦ hab (Prod.ext ((hi a ha).trans (hi b hb).symm) h))
    have := hdist u hu w hw huw; have := hdist w hw v hv hvw.symm; have := hdist u hu v hv huv
    omega

private lemma card_part_powersetCard {a r k : ℕ} (i : Fin a) :
    Nat.card {S : Finset (Fin a × Fin r) // (∀ u ∈ S, u.1 = i) ∧ S.card = k} = r.choose k := by
  let emb : Fin r ↪ Fin a × Fin r := ⟨fun l ↦ (i, l), fun _ _ h ↦ congrArg Prod.snd h⟩
  let g : ((Finset.univ : Finset (Fin r)).powersetCard k) →
      {S : Finset (Fin a × Fin r) // (∀ u ∈ S, u.1 = i) ∧ S.card = k} := fun T ↦
    ⟨T.1.map emb, fun u hu ↦ by obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hu; rfl,
      by simp [(Finset.mem_powersetCard.mp T.2).2]⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ heq ↦ Subtype.ext (Finset.map_injective emb (congrArg Subtype.val heq)),
      fun S ↦ ?_⟩
    have hinj : Set.InjOn Prod.snd (S.1 : Set (Fin a × Fin r)) := fun x hx y hy hxy ↦
      Prod.ext ((S.2.1 x hx).trans (S.2.1 y hy).symm) hxy
    refine ⟨⟨S.1.image Prod.snd, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_image_of_injOn hinj, S.2.2]⟩⟩, Subtype.ext (by
      ext ⟨j, l⟩
      simp only [g, Finset.mem_map, Finset.mem_image, emb, Prod.ext_iff]
      exact ⟨fun ⟨l', ⟨u, hu, hl'⟩, hj, hl⟩ ↦
        (Prod.ext ((S.2.1 u hu).trans hj) (hl'.trans hl) : u = (j, l)) ▸ hu,
        fun hm ↦ ⟨l, ⟨(j, l), hm, rfl⟩, (S.2.1 _ hm).symm, rfl⟩⟩)⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_gp_tStar_two {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    Nat.card {S : Finset (Fin 2 × Fin r) //
      IsGeneralPositionSet (tStarGraph r 2) (S : Set _) ∧ S.card = k} = 2 * r.choose k := by
  classical
  let val := @Subtype.val (Finset (Fin 2 × Fin r))
    (fun S ↦ IsGeneralPositionSet (tStarGraph r 2) (S : Set _) ∧ S.card = k)
  let g :
      {S : Finset (Fin 2 × Fin r) // (∀ u ∈ S, u.1 = 0) ∧ S.card = k} ⊕
      {S : Finset (Fin 2 × Fin r) // (∀ u ∈ S, u.1 = 1) ∧ S.card = k} →
      {S : Finset (Fin 2 × Fin r) //
        IsGeneralPositionSet (tStarGraph r 2) (S : Set _) ∧ S.card = k}
    | .inl S => ⟨S.1, (isGeneralPositionSet_tStarGraph_two_iff hr (by rw [S.2.2]; exact hk)).mpr
        (Or.inl S.2.1), S.2.2⟩
    | .inr S => ⟨S.1, (isGeneralPositionSet_tStarGraph_two_iff hr (by rw [S.2.2]; exact hk)).mpr
        (Or.inr S.2.1), S.2.2⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, fun S ↦ ?_⟩
    · rintro (S | S) (T | T) heq <;> dsimp only [g] at heq <;>
        have hval : S.1 = T.1 := congrArg val heq
      · exact congrArg Sum.inl (Subtype.ext hval)
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [S.2.2]; omega)
        have h0 := S.2.1 u hu; have h1 := T.2.1 u (hval ▸ hu); simp_all
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [S.2.2]; omega)
        have h1 := S.2.1 u hu; have h0 := T.2.1 u (hval ▸ hu); simp_all
      · exact congrArg Sum.inr (Subtype.ext hval)
    · rcases (isGeneralPositionSet_tStarGraph_two_iff hr (by rw [S.2.2]; exact hk)).mp S.2.1
        with h | h
      · exact ⟨.inl ⟨S.1, h, S.2.2⟩, rfl⟩
      · exact ⟨.inr ⟨S.1, h, S.2.2⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sum,
    card_part_powersetCard (0 : Fin 2), card_part_powersetCard (1 : Fin 2)]
  ring

private lemma tStarGraph_two_coeff {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    (generalPositionPoly (tStarGraph r 2)).coeff k =
      if k = 0 then 1 else if k = 1 then ((2 * r : ℕ) : ℤ)
      else if k = 2 then (((2 * r).choose 2 : ℕ) : ℤ) else ((2 * r.choose k : ℕ) : ℤ) := by
  rcases k with _ | _ | _ | k <;>
    [simp; simp; simp; (rw [generalPositionPoly_coeff, card_gp_tStar_two hr (by omega)]; rfl)]

/-- Exact general position polynomial of `tStarGraph r 2` when `3 ≤ r`. -/
theorem generalPositionPoly_tStarGraph_two {r : ℕ} (hr : 3 ≤ r) :
    generalPositionPoly (tStarGraph r 2) =
      1 + ((2 * r : ℕ) : ℤ) • Polynomial.X +
        (((2 * r).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ∑ k ∈ Finset.Icc 3 r, ((2 * r.choose k : ℕ) : ℤ) • Polynomial.X ^ k := by
  ext k
  have hsum := sum_Icc_smul_X_pow_coeff (a := 3) (b := r)
    (fun j ↦ ((2 * r.choose j : ℕ) : ℤ))
    (fun j hj ↦ by rw [Nat.choose_eq_zero_of_lt hj, mul_zero, Nat.cast_zero]) k
  rw [tStarGraph_two_coeff hr]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, hsum]
  rcases k with _ | _ | _ | k <;> simp

/-- Exact general position polynomial of `tStarGraph 2 a` when `3 ≤ a`. -/
theorem generalPositionPoly_tStarGraph_r_two {a : ℕ} (ha : 3 ≤ a) :
    generalPositionPoly (tStarGraph 2 a) =
      1 + ((2 * a : ℕ) : ℤ) • Polynomial.X +
        (((2 * a).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ∑ k ∈ Finset.Icc 3 a, ((2 * a.choose k : ℕ) : ℤ) • Polynomial.X ^ k := by
  rw [generalPositionPoly_tStarGraph_comm, generalPositionPoly_tStarGraph_two ha]

end SmallAndTwoParts

/-! ### Exact General Position Polynomial for `r ≥ 3, a ≥ 3` -/

section LargeTStar

private lemma reachable_tStarGraph_ge_three {r a : ℕ} (hr : 3 ≤ r) (ha : 3 ≤ a)
    (u v : Fin a × Fin r) : (tStarGraph r a).Reachable u v := by
  rcases eq_or_ne u v with rfl | _
  · exact Reachable.refl u
  · by_cases hadj : (tStarGraph r a).Adj u v
    · exact hadj.reachable
    · obtain ⟨i', hi1, hi2⟩ := exists_ne_two_fin ha u.1 v.1
      obtain ⟨l', hl1, hl2⟩ := exists_ne_two_fin hr u.2 v.2
      have h1 : (tStarGraph r a).Adj u (i', l') := ⟨hi1.symm, hl1.symm⟩
      have h2 : (tStarGraph r a).Adj (i', l') v := ⟨hi2, hl2⟩
      exact h1.reachable.trans h2.reachable

private lemma dist_tStarGraph_ge_three_le_two {r a : ℕ} (hr : 3 ≤ r) (ha : 3 ≤ a)
    (u v : Fin a × Fin r) : (tStarGraph r a).dist u v ≤ 2 := by
  rcases eq_or_ne u v with rfl | _
  · simp
  · by_cases hadj : (tStarGraph r a).Adj u v
    · rw [dist_eq_one_iff_adj.mpr hadj]; omega
    · obtain ⟨i', hi1, hi2⟩ := exists_ne_two_fin ha u.1 v.1
      obtain ⟨l', hl1, hl2⟩ := exists_ne_two_fin hr u.2 v.2
      have h1 : (tStarGraph r a).Adj u (i', l') := ⟨hi1.symm, hl1.symm⟩
      have h2 : (tStarGraph r a).Adj (i', l') v := ⟨hi2, hl2⟩
      exact dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))

private lemma dist_tStarGraph_ge_three_eq_two {r a : ℕ} (hr : 3 ≤ r) (ha : 3 ≤ a)
    {u v : Fin a × Fin r} (huv : u ≠ v) (hnadj : ¬ (tStarGraph r a).Adj u v) :
    (tStarGraph r a).dist u v = 2 := by
  have hle := dist_tStarGraph_ge_three_le_two hr ha u v
  have hpos := (reachable_tStarGraph_ge_three hr ha u v).pos_dist_of_ne huv
  have hne1 : (tStarGraph r a).dist u v ≠ 1 := fun h ↦ hnadj (dist_eq_one_iff_adj.mp h)
  omega

private lemma isGeneralPositionSet_tStarGraph_ge_three_iff {r a : ℕ} (hr : 3 ≤ r) (ha : 3 ≤ a)
    {S : Set (Fin a × Fin r)} :
    IsGeneralPositionSet (tStarGraph r a) S ↔
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
        (tStarGraph r a).Adj u w → (tStarGraph r a).Adj w v → u ≠ v →
          (tStarGraph r a).Adj u v := by
  rw [isGeneralPositionSet_iff_dist]
  refine ⟨fun hgp u hu v hv w hw huw hwv huv ↦ by_contra fun hnad ↦ ?_,
    fun hp3 u v w hu hv hw huv huw hvw ⟨_, hd⟩ ↦ ?_⟩
  · have := dist_eq_one_iff_adj.mpr huw; have := dist_eq_one_iff_adj.mpr hwv
    have := dist_tStarGraph_ge_three_eq_two hr ha huv hnad
    exact hgp hu hv hw huv huw.ne hwv.ne.symm ⟨reachable_tStarGraph_ge_three hr ha u v, by omega⟩
  · have := dist_tStarGraph_ge_three_le_two hr ha u v
    have := (reachable_tStarGraph_ge_three hr ha u w).pos_dist_of_ne huw
    have := (reachable_tStarGraph_ge_three hr ha w v).pos_dist_of_ne hvw.symm
    have := dist_eq_one_iff_adj.mpr (hp3 u hu v hv w hw
      (dist_eq_one_iff_adj.mp (by omega)) (dist_eq_one_iff_adj.mp (by omega)) huv)
    omega

private def IsSinglePart {r a : ℕ} (S : Finset (Fin a × Fin r)) : Prop :=
  ∃ i : Fin a, ∀ u ∈ S, u.1 = i

private def IsSingleLabel {r a : ℕ} (S : Finset (Fin a × Fin r)) : Prop :=
  ∃ l : Fin r, ∀ u ∈ S, u.2 = l

private def IsTStarClique {r a : ℕ} (S : Finset (Fin a × Fin r)) : Prop :=
  (tStarGraph r a).IsClique (S : Set (Fin a × Fin r))

private def IsBoxThree {r a : ℕ} (S : Finset (Fin a × Fin r)) : Prop :=
  ∃ (A : Finset (Fin a)) (B : Finset (Fin r)),
    A.card = 2 ∧ B.card = 2 ∧ S.card = 3 ∧ S ⊆ A ×ˢ B

private def IsBoxFour {r a : ℕ} (S : Finset (Fin a × Fin r)) : Prop :=
  ∃ (A : Finset (Fin a)) (B : Finset (Fin r)), A.card = 2 ∧ B.card = 2 ∧ S = A ×ˢ B

private lemma eq_of_ne_of_card_two {α : Type*} {A : Finset α} (hA : A.card = 2)
    {x y z : α} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hxz : x ≠ z) (hzy : z ≠ y) :
    x = y := by
  classical
  obtain ⟨a, b, _, heq⟩ := Finset.card_eq_two.mp hA
  rw [heq] at hx hy hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | contradiction

private lemma isGeneralPositionSet_tStar_ge_three_cases {r a : ℕ} (hr : 3 ≤ r) (ha : 3 ≤ a)
    {S : Finset (Fin a × Fin r)} (hcard : 3 ≤ S.card) :
    IsGeneralPositionSet (tStarGraph r a) (S : Set _) ↔
      IsSinglePart S ∨ IsSingleLabel S ∨ IsTStarClique S ∨ IsBoxThree S ∨ IsBoxFour S := by
  rw [isGeneralPositionSet_tStarGraph_ge_three_iff hr ha]
  refine ⟨fun hp3 ↦ ?_, fun hcases ↦ ?_⟩
  · by_cases hedge : ∃ u ∈ S, ∃ v ∈ S, (tStarGraph r a).Adj u v
    · obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hedge
      simp only [tStarGraph_adj] at huv₀
      have hdich : ∀ w ∈ S, w ≠ u₀ → w ≠ v₀ →
          ((tStarGraph r a).Adj w u₀ ∧ (tStarGraph r a).Adj w v₀) ∨
          (¬ (tStarGraph r a).Adj w u₀ ∧ ¬ (tStarGraph r a).Adj w v₀) := fun w hw hwu hwv ↦ by
        by_cases h1 : (tStarGraph r a).Adj w u₀
        · exact Or.inl ⟨h1, hp3 w hw v₀ hv₀ u₀ hu₀ h1 (tStarGraph_adj.mpr huv₀) hwv⟩
        · exact Or.inr ⟨h1, fun h2 ↦ h1 (hp3 w hw u₀ hu₀ v₀ hv₀ h2
            ⟨huv₀.1.symm, huv₀.2.symm⟩ hwu)⟩
      have hbox_mem : ∀ z, ¬ (tStarGraph r a).Adj z u₀ → ¬ (tStarGraph r a).Adj z v₀ →
          (z.1 = u₀.1 ∧ z.2 = v₀.2) ∨ (z.1 = v₀.1 ∧ z.2 = u₀.2) := fun z hzu hzv ↦ by
        simp only [tStarGraph_adj, not_and, not_not] at hzu hzv
        by_cases h1 : z.1 = u₀.1
        · exact Or.inl ⟨h1, hzv (h1 ▸ huv₀.1)⟩
        · have h2 : z.2 = u₀.2 := hzu h1
          exact Or.inr ⟨by_contra fun h3 ↦ huv₀.2 (h2.symm.trans (hzv h3)), h2⟩
      have hnot_both : ∀ w ∈ S, ∀ z ∈ S, w ≠ u₀ → w ≠ v₀ →
          (tStarGraph r a).Adj w u₀ → (tStarGraph r a).Adj w v₀ →
          ¬ (tStarGraph r a).Adj z u₀ → ¬ (tStarGraph r a).Adj z v₀ → False := by
        intro w hw z hz _ _ hwu hwv hzu hzv
        have hzmem := hbox_mem z hzu hzv
        have hzw : (tStarGraph r a).Adj z w := by
          rcases hzmem with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
          · exact ⟨hz1.symm ▸ hwu.1.symm, hz2.symm ▸ hwv.2.symm⟩
          · exact ⟨hz1.symm ▸ hwv.1.symm, hz2.symm ▸ hwu.2.symm⟩
        have hzu_ne : z ≠ u₀ := by
          rcases hzmem with ⟨_, hz2⟩ | ⟨hz1, _⟩
          · intro h; exact huv₀.2 ((congrArg Prod.snd h).symm.trans hz2)
          · intro h; exact huv₀.1 ((congrArg Prod.fst h).symm.trans hz1)
        exact absurd (hp3 z hz u₀ hu₀ w hw hzw hwu hzu_ne) hzu
      by_cases hex : ∃ w ∈ S, w ≠ u₀ ∧ w ≠ v₀ ∧ (tStarGraph r a).Adj w u₀
      · obtain ⟨w₀, hw₀, hwu₀, hwv₀, hwa⟩ := hex
        have hwb : (tStarGraph r a).Adj w₀ v₀ :=
          ((hdich w₀ hw₀ hwu₀ hwv₀).resolve_right (fun h ↦ h.1 hwa)).2
        right; right; left
        have hall : ∀ x ∈ S, x = u₀ ∨ (tStarGraph r a).Adj x u₀ := fun x hx ↦ by
          by_cases hxu : x = u₀
          · exact Or.inl hxu
          · by_cases hxv : x = v₀
            · exact Or.inr (hxv ▸ ⟨huv₀.1.symm, huv₀.2.symm⟩)
            · rcases hdich x hx hxu hxv with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact Or.inr h1
              · exact False.elim (hnot_both w₀ hw₀ x hx hwu₀ hwv₀ hwa hwb h1 h2)
        intro x hx y hy hxy
        rcases hall x hx with rfl | hxu <;> rcases hall y hy with rfl | hyu
        · exact absurd rfl hxy
        · exact hyu.symm
        · exact hxu
        · exact hp3 x hx y hy u₀ hu₀ hxu hyu.symm hxy
      · push Not at hex
        have hsub : S ⊆ ({u₀.1, v₀.1} : Finset (Fin a)) ×ˢ ({u₀.2, v₀.2} : Finset (Fin r)) := by
          intro z hz
          by_cases hzu : z = u₀
          · subst hzu; simp
          · by_cases hzv : z = v₀
            · subst hzv; simp
            · have hn1 := hex z hz hzu hzv
              have hn2 := ((hdich z hz hzu hzv).resolve_left (fun h ↦ hn1 h.1)).2
              rcases hbox_mem z hn1 hn2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        have hA : ({u₀.1, v₀.1} : Finset (Fin a)).card = 2 := Finset.card_pair huv₀.1
        have hB : ({u₀.2, v₀.2} : Finset (Fin r)).card = 2 := Finset.card_pair huv₀.2
        have hle4 : S.card ≤ 4 :=
          (Finset.card_le_card hsub).trans (by rw [Finset.card_product, hA, hB])
        rcases eq_or_lt_of_le hle4 with h4 | hlt4
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hA, hB,
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_product, hA, hB, h4])⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hA, hB, by omega, hsub⟩)))
    · push Not at hedge
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      by_cases hpart : ∀ v ∈ S, v.1 = u₀.1
      · exact Or.inl ⟨u₀.1, hpart⟩
      · push Not at hpart; obtain ⟨v₀, hv₀, hv1⟩ := hpart
        have hv2 : v₀.2 = u₀.2 := by_contra fun hne ↦
          hedge u₀ hu₀ v₀ hv₀ ⟨Ne.symm hv1, Ne.symm hne⟩
        refine Or.inr (Or.inl ⟨u₀.2, fun w hw ↦ by_contra fun hw2 ↦ ?_⟩)
        by_cases hw1 : w.1 = u₀.1
        · exact hedge w hw v₀ hv₀ ⟨hw1.symm ▸ Ne.symm hv1, hv2.symm ▸ hw2⟩
        · exact hedge w hw u₀ hu₀ ⟨hw1, hw2⟩
  · have hbox_gp : ∀ {A : Finset (Fin a)} {B : Finset (Fin r)},
        A.card = 2 → B.card = 2 → S ⊆ A ×ˢ B → ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
          (tStarGraph r a).Adj u w → (tStarGraph r a).Adj w v → u ≠ v →
          (tStarGraph r a).Adj u v := by
      intro A B hA hB hsub u hu v hv w hw huw hwv huv
      have hu' := Finset.mem_product.mp (hsub hu)
      have hv' := Finset.mem_product.mp (hsub hv)
      have hw' := Finset.mem_product.mp (hsub hw)
      exact absurd (Prod.ext (eq_of_ne_of_card_two hA hu'.1 hv'.1 hw'.1 huw.1 hwv.1)
        (eq_of_ne_of_card_two hB hu'.2 hv'.2 hw'.2 huw.2 hwv.2)) huv
    rcases hcases with ⟨i, hi⟩ | ⟨l, hl⟩ | hcl | ⟨A, B, hA, hB, _, hsub⟩ |
        ⟨A, B, hA, hB, rfl⟩
    · intro u hu _ _ w hw huw _ _; simp [hi u hu, hi w hw] at huw
    · intro u hu _ _ w hw huw _ _; simp [hl u hu, hl w hw] at huw
    · intro u hu v hv _ _ _ _ huv; exact hcl hu hv huv
    · exact hbox_gp hA hB hsub
    · exact hbox_gp hA hB Finset.Subset.rfl

private lemma card_singlePart {a r k : ℕ} (hk : 1 ≤ k) :
    Nat.card {S : Finset (Fin a × Fin r) // IsSinglePart S ∧ S.card = k} = a * r.choose k := by
  let mk : Fin a → Fin r ↪ Fin a × Fin r := fun i ↦
    ⟨fun l ↦ (i, l), fun _ _ h ↦ congrArg Prod.snd h⟩
  let g : Fin a × ((Finset.univ : Finset (Fin r)).powersetCard k) →
      {S : Finset (Fin a × Fin r) // IsSinglePart S ∧ S.card = k} := fun ⟨i, T⟩ ↦
    ⟨T.1.map (mk i), ⟨i, fun u hu ↦ by obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hu; rfl⟩,
      by simp [(Finset.mem_powersetCard.mp T.2).2]⟩
  have hg : Function.Bijective g := by
    refine ⟨fun ⟨i₁, T₁⟩ ⟨i₂, T₂⟩ heq ↦ ?_, fun S ↦ ?_⟩
    · have hS : T₁.1.map (mk i₁) = T₂.1.map (mk i₂) := congrArg Subtype.val heq
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp T₁.2).2]; exact hk)
      obtain ⟨_, _, hpair⟩ := Finset.mem_map.mp (hS ▸ Finset.mem_map_of_mem (mk i₁) hl)
      obtain rfl : i₂ = i₁ := congrArg Prod.fst hpair
      exact Prod.ext rfl (Subtype.ext (Finset.map_injective (mk i₂) hS))
    · obtain ⟨i, hi⟩ := S.2.1
      have hinj : Set.InjOn Prod.snd (S.1 : Set (Fin a × Fin r)) := fun u hu v hv h2 ↦
        Prod.ext ((hi u hu).trans (hi v hv).symm) h2
      refine ⟨⟨i, ⟨S.1.image Prod.snd, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_image_of_injOn hinj, S.2.2]⟩⟩⟩, Subtype.ext (by
        ext ⟨j, l⟩
        simp only [g, mk, Finset.mem_map, Finset.mem_image, Prod.ext_iff]
        exact ⟨fun ⟨l', ⟨u, hu, hl'⟩, hj, hl⟩ ↦
          (Prod.ext ((hi u hu).trans hj) (hl'.trans hl) : u = (j, l)) ▸ hu,
          fun hm ↦ ⟨l, ⟨(j, l), hm, rfl⟩, (hi _ hm).symm, rfl⟩⟩)⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma card_singleLabel {a r k : ℕ} (hk : 1 ≤ k) :
    Nat.card {S : Finset (Fin a × Fin r) // IsSingleLabel S ∧ S.card = k} = r * a.choose k := by
  have e : {S : Finset (Fin a × Fin r) // IsSingleLabel S ∧ S.card = k} ≃
      {T : Finset (Fin r × Fin a) // IsSinglePart T ∧ T.card = k} :=
    ⟨fun S ↦ ⟨S.1.map (Equiv.prodComm (Fin a) (Fin r)).toEmbedding,
        let ⟨l, hl⟩ := S.2.1; ⟨l, fun v hv ↦ by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv; exact hl u hu⟩, by simp [S.2.2]⟩,
      fun T ↦ ⟨T.1.map (Equiv.prodComm (Fin r) (Fin a)).toEmbedding,
        let ⟨l, hl⟩ := T.2.1; ⟨l, fun u hu ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu; exact hl v hv⟩, by simp [T.2.2]⟩,
      fun S ↦ Subtype.ext (by ext ⟨i, l⟩; simp), fun T ↦ Subtype.ext (by ext ⟨l, i⟩; simp)⟩
  rw [Nat.card_congr e, card_singlePart hk]

private lemma tStarClique_uniq {a r : ℕ} {S : Finset (Fin a × Fin r)} (hcl : IsTStarClique S)
    {i : Fin a} (hi : i ∈ S.image Prod.fst) : ∃! l : Fin r, (i, l) ∈ S := by
  obtain ⟨⟨i', l⟩, hm, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨l, hm, fun l' hm' ↦ by_contra fun hne ↦
    (hcl hm' hm (fun h ↦ hne (congrArg Prod.snd h))).1 rfl⟩

private lemma card_tStarClique {a r k : ℕ} :
    Nat.card {S : Finset (Fin a × Fin r) // IsTStarClique S ∧ S.card = k} =
      k.factorial * a.choose k * r.choose k := by
  let emb : ∀ {A : Finset (Fin a)}, (↥A ↪ Fin r) → (↥A ↪ Fin a × Fin r) := fun f ↦
    ⟨fun i ↦ (i.1, f i), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩
  have himg : ∀ (A : Finset (Fin a)) (f : ↥A ↪ Fin r),
      (A.attach.map (emb f)).image Prod.fst = A := fun A f ↦ by
    ext i
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, emb]
    exact ⟨fun ⟨_, ⟨i', hi', hpair⟩, hi⟩ ↦ by rw [← hi, ← congrArg Prod.fst hpair]; exact hi',
      fun hi ↦ ⟨(i, f ⟨i, hi⟩), ⟨i, hi, rfl⟩, rfl⟩⟩
  let g : (Σ A : (Finset.univ : Finset (Fin a)).powersetCard k, (↥A.1 ↪ Fin r)) →
      {S : Finset (Fin a × Fin r) // IsTStarClique S ∧ S.card = k} := fun ⟨A, f⟩ ↦
    ⟨A.1.attach.map (emb f), fun u hu v hv huv ↦ by
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp hv
      have hi : i₁ ≠ i₂ := fun h ↦ huv (by subst h; rfl)
      exact ⟨fun h ↦ hi (Subtype.ext h), fun h ↦ hi (f.injective h)⟩,
      by rw [Finset.card_map, Finset.card_attach, (Finset.mem_powersetCard.mp A.2).2]⟩
  have hg : Function.Bijective g := by
    refine ⟨fun ⟨A₁, f₁⟩ ⟨A₂, f₂⟩ heq ↦ ?_, fun S ↦ ?_⟩
    · have hS : A₁.1.attach.map (emb f₁) = A₂.1.attach.map (emb f₂) := congrArg Subtype.val heq
      have hA : A₁ = A₂ := Subtype.ext (by rw [← himg A₁.1 f₁, hS, himg A₂.1 f₂])
      subst hA; congr 1; apply DFunLike.ext; rintro ⟨i, hi⟩
      obtain ⟨⟨i', hi'⟩, _, hpair⟩ := Finset.mem_map.mp
        (hS ▸ Finset.mem_map_of_mem (emb f₁) (Finset.mem_attach _ ⟨i, hi⟩))
      obtain rfl : i' = i := congrArg Prod.fst hpair
      exact (congrArg Prod.snd hpair).symm
    · have hinj1 : Set.InjOn Prod.fst (S.1 : Set (Fin a × Fin r)) := fun u hu v hv h1 ↦ by
        by_contra hne; exact (S.2.1 hu hv hne).1 h1
      let A : (Finset.univ : Finset (Fin a)).powersetCard k :=
        ⟨S.1.image Prod.fst, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injOn hinj1, S.2.2]⟩⟩
      let lfn (i : ↥A.1) := Classical.choose (tStarClique_uniq S.2.1 i.2)
      let f : ↥A.1 ↪ Fin r := ⟨lfn, fun i₁ i₂ heq ↦ by_contra fun hne ↦ by
        have hp : (i₁.1, lfn i₁) ≠ (i₂.1, lfn i₂) :=
          fun h ↦ hne (Subtype.ext (congrArg Prod.fst h))
        exact (S.2.1 (Classical.choose_spec (tStarClique_uniq S.2.1 i₁.2)).1
          (Classical.choose_spec (tStarClique_uniq S.2.1 i₂.2)).1 hp).2 heq⟩
      refine ⟨⟨A, f⟩, Subtype.ext (by
        ext ⟨j, l⟩
        simp only [g, emb, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
          Prod.ext_iff]
        refine ⟨fun ⟨j', hj', h1, h2⟩ ↦ ?_, fun hm ↦ ⟨j, Finset.mem_image_of_mem _ hm, rfl, ?_⟩⟩
        · rw [← h1, ← h2]
          exact (Classical.choose_spec (tStarClique_uniq S.2.1 hj')).1
        · exact ((Classical.choose_spec
            (tStarClique_uniq S.2.1 (Finset.mem_image_of_mem _ hm))).2 l hm).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma]
  have hfib : ∀ A : (Finset.univ : Finset (Fin a)).powersetCard k,
      Nat.card (↥A.1 ↪ Fin r) = k.factorial * r.choose k := fun A ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
      (Finset.mem_powersetCard.mp A.2).2, Nat.descFactorial_eq_factorial_mul_choose]
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Fintype.card_fin, smul_eq_mul]
  ring

private lemma prod_two_two_recover {a r : ℕ} {A : Finset (Fin a)} {B : Finset (Fin r)}
    (hA : A.card = 2) (hB : B.card = 2) {S : Finset (Fin a × Fin r)}
    (hsub : S ⊆ A ×ˢ B) (hS : 3 ≤ S.card) :
    S.image Prod.fst = A ∧ S.image Prod.snd = B := by
  refine ⟨Finset.Subset.antisymm ?_ ?_, Finset.Subset.antisymm ?_ ?_⟩
  · intro i hi; obtain ⟨_, hm, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (hsub hm)).1
  · intro i hi; by_contra hni
    have hsub1 : S ⊆ (A.erase i) ×ˢ B := fun ⟨j, l⟩ hj ↦ Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨fun h ↦ hni (Finset.mem_image.mpr ⟨(j, l), hj, h⟩),
        (Finset.mem_product.mp (hsub hj)).1⟩, (Finset.mem_product.mp (hsub hj)).2⟩
    have hle := Finset.card_le_card hsub1
    rw [Finset.card_product, Finset.card_erase_of_mem hi, hA, hB] at hle; omega
  · intro l hl; obtain ⟨_, hm, rfl⟩ := Finset.mem_image.mp hl
    exact (Finset.mem_product.mp (hsub hm)).2
  · intro l hl; by_contra hnl
    have hsub1 : S ⊆ A ×ˢ (B.erase l) := fun ⟨i, j⟩ hj ↦ Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp (hsub hj)).1,
        Finset.mem_erase.mpr ⟨fun h ↦ hnl (Finset.mem_image.mpr ⟨(i, j), hj, h⟩),
          (Finset.mem_product.mp (hsub hj)).2⟩⟩
    have hle := Finset.card_le_card hsub1
    rw [Finset.card_product, Finset.card_erase_of_mem hl, hA, hB] at hle; omega

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  cases m with
  | zero => simp
  | succ k =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (k + 1) 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two,
      Nat.add_sub_cancel] at h
    rw [Nat.add_sub_cancel]; exact h.symm.trans (mul_comm k (k + 1))

private lemma card_boxThree {a r : ℕ} :
    Nat.card {S : Finset (Fin a × Fin r) // IsBoxThree S} = 2 * a * (a - 1) * r.choose 2 := by
  let g : (Σ p : ((Finset.univ : Finset (Fin a)).powersetCard 2) ×
        ((Finset.univ : Finset (Fin r)).powersetCard 2), (p.1.1 ×ˢ p.2.1).powersetCard 3) →
      {S : Finset (Fin a × Fin r) // IsBoxThree S} := fun ⟨⟨A, B⟩, S⟩ ↦
    ⟨S.1, A.1, B.1, (Finset.mem_powersetCard.mp A.2).2, (Finset.mem_powersetCard.mp B.2).2,
      (Finset.mem_powersetCard.mp S.2).2, (Finset.mem_powersetCard.mp S.2).1⟩
  have hg : Function.Bijective g := by
    refine ⟨fun ⟨⟨A₁, B₁⟩, S₁⟩ ⟨⟨A₂, B₂⟩, S₂⟩ heq ↦ ?_, fun S ↦ ?_⟩
    · have hS : S₁.1 = S₂.1 := congrArg Subtype.val heq
      obtain ⟨hA₁, hB₁⟩ := prod_two_two_recover (Finset.mem_powersetCard.mp A₁.2).2
        (Finset.mem_powersetCard.mp B₁.2).2 (Finset.mem_powersetCard.mp S₁.2).1
        (by rw [(Finset.mem_powersetCard.mp S₁.2).2])
      obtain ⟨hA₂, hB₂⟩ := prod_two_two_recover (Finset.mem_powersetCard.mp A₂.2).2
        (Finset.mem_powersetCard.mp B₂.2).2 (Finset.mem_powersetCard.mp S₂.2).1
        (by rw [(Finset.mem_powersetCard.mp S₂.2).2])
      have hA : A₁ = A₂ := Subtype.ext (by rw [← hA₁, hS, hA₂])
      have hB : B₁ = B₂ := Subtype.ext (by rw [← hB₁, hS, hB₂])
      subst hA hB; exact congrArg (Sigma.mk _) (Subtype.ext hS)
    · obtain ⟨A, B, hA, hB, h3, hsub⟩ := S.2
      exact ⟨⟨⟨⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩⟩,
        ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩⟩⟩,
        ⟨S.1, Finset.mem_powersetCard.mpr ⟨hsub, h3⟩⟩⟩, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma]
  have hfib : ∀ p : ((Finset.univ : Finset (Fin a)).powersetCard 2) ×
      ((Finset.univ : Finset (Fin r)).powersetCard 2),
      Nat.card ((p.1.1 ×ˢ p.2.1).powersetCard 3) = 4 := fun p ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_product,
      (Finset.mem_powersetCard.mp p.1.2).2, (Finset.mem_powersetCard.mp p.2.2).2]; decide
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    Finset.card_powersetCard, Fintype.card_fin, smul_eq_mul]
  calc a.choose 2 * r.choose 2 * 4 = 2 * (2 * a.choose 2) * r.choose 2 := by ring
    _ = 2 * a * (a - 1) * r.choose 2 := by rw [two_mul_choose_two]; ring

private lemma card_boxFour {a r : ℕ} :
    Nat.card {S : Finset (Fin a × Fin r) // IsBoxFour S} = a.choose 2 * r.choose 2 := by
  let g : ((Finset.univ : Finset (Fin a)).powersetCard 2) ×
      ((Finset.univ : Finset (Fin r)).powersetCard 2) →
      {S : Finset (Fin a × Fin r) // IsBoxFour S} := fun ⟨A, B⟩ ↦
    ⟨A.1 ×ˢ B.1, A.1, B.1, (Finset.mem_powersetCard.mp A.2).2,
      (Finset.mem_powersetCard.mp B.2).2, rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨fun ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ heq ↦ ?_, fun S ↦ ?_⟩
    · have hS : A₁.1 ×ˢ B₁.1 = A₂.1 ×ˢ B₂.1 := congrArg Subtype.val heq
      obtain ⟨hA₁, hB₁⟩ := prod_two_two_recover (Finset.mem_powersetCard.mp A₁.2).2
        (Finset.mem_powersetCard.mp B₁.2).2 Finset.Subset.rfl (by
          rw [Finset.card_product, (Finset.mem_powersetCard.mp A₁.2).2,
            (Finset.mem_powersetCard.mp B₁.2).2]; decide)
      obtain ⟨hA₂, hB₂⟩ := prod_two_two_recover (Finset.mem_powersetCard.mp A₂.2).2
        (Finset.mem_powersetCard.mp B₂.2).2 Finset.Subset.rfl (by
          rw [Finset.card_product, (Finset.mem_powersetCard.mp A₂.2).2,
            (Finset.mem_powersetCard.mp B₂.2).2]; decide)
      exact Prod.ext (Subtype.ext (by rw [← hA₁, hS, hA₂])) (Subtype.ext (by rw [← hB₁, hS, hB₂]))
    · obtain ⟨A, B, hA, hB, hEq⟩ := S.2
      exact ⟨⟨⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩⟩,
        ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩⟩⟩, Subtype.ext hEq.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]

private lemma card_gp_tStar_ge_three {r a k : ℕ} (hr : 3 ≤ r) (ha : 3 ≤ a) (hk : 3 ≤ k) :
    Nat.card {S : Finset (Fin a × Fin r) //
      IsGeneralPositionSet (tStarGraph r a) (S : Set _) ∧ S.card = k} =
      a * r.choose k + r * a.choose k + k.factorial * a.choose k * r.choose k +
        (if k = 3 then 2 * a * (a - 1) * r.choose 2 else 0) +
        (if k = 4 then a.choose 2 * r.choose 2 else 0) := by
  classical
  have hP : ∀ {S : Finset (Fin a × Fin r)}, IsSinglePart S →
      (S.image Prod.fst).card ≤ 1 ∧ (S.image Prod.snd).card = S.card := fun ⟨i, hi⟩ ↦
    ⟨Finset.card_le_one.mpr fun _ hx _ hy ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact (hi u hu).trans (hi v hv).symm,
     Finset.card_image_of_injOn fun _ hu _ hv h2 ↦
       Prod.ext ((hi _ hu).trans (hi _ hv).symm) h2⟩
  have hL : ∀ {S : Finset (Fin a × Fin r)}, IsSingleLabel S →
      (S.image Prod.snd).card ≤ 1 ∧ (S.image Prod.fst).card = S.card := fun ⟨l, hl⟩ ↦
    ⟨Finset.card_le_one.mpr fun _ hx _ hy ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact (hl u hu).trans (hl v hv).symm,
     Finset.card_image_of_injOn fun _ hu _ hv h1 ↦
       Prod.ext h1 ((hl _ hu).trans (hl _ hv).symm)⟩
  have hC : ∀ {S : Finset (Fin a × Fin r)}, IsTStarClique S →
      (S.image Prod.fst).card = S.card ∧ (S.image Prod.snd).card = S.card := fun hcl ↦
    ⟨Finset.card_image_of_injOn fun u hu v hv h1 ↦ by_contra fun hne ↦ (hcl hu hv hne).1 h1,
     Finset.card_image_of_injOn fun u hu v hv h2 ↦ by_contra fun hne ↦ (hcl hu hv hne).2 h2⟩
  have hB3s : ∀ {S : Finset (Fin a × Fin r)}, IsBoxThree S →
      (S.image Prod.fst).card = 2 ∧ (S.image Prod.snd).card = 2 ∧ S.card = 3 := by
    rintro S ⟨A, B, hA, hB, h3, hsub⟩
    obtain ⟨hf, hs⟩ := prod_two_two_recover hA hB hsub (by omega)
    exact ⟨by rw [hf, hA], by rw [hs, hB], h3⟩
  have hB4s : ∀ {S : Finset (Fin a × Fin r)}, IsBoxFour S →
      (S.image Prod.fst).card = 2 ∧ (S.image Prod.snd).card = 2 ∧ S.card = 4 := by
    rintro S ⟨A, B, hA, hB, rfl⟩
    have h4 : (A ×ˢ B).card = 4 := by rw [Finset.card_product, hA, hB]
    obtain ⟨hf, hs⟩ := prod_two_two_recover hA hB Finset.Subset.rfl (by omega)
    exact ⟨by rw [hf, hA], by rw [hs, hB], h4⟩
  have hiff {T : Finset (Fin a × Fin r)} (hT : T.card = k) :=
    isGeneralPositionSet_tStar_ge_three_cases hr ha (hT ▸ hk) (S := T)
  let B3 : Type := {S : Finset (Fin a × Fin r) // IsBoxThree S ∧ S.card = k}
  let B4 : Type := {S : Finset (Fin a × Fin r) // IsBoxFour S ∧ S.card = k}
  let g :
      ({S : Finset (Fin a × Fin r) // IsSinglePart S ∧ S.card = k} ⊕
       {S : Finset (Fin a × Fin r) // IsSingleLabel S ∧ S.card = k}) ⊕
      ({S : Finset (Fin a × Fin r) // IsTStarClique S ∧ S.card = k} ⊕ (B3 ⊕ B4)) →
      {S : Finset (Fin a × Fin r) //
        IsGeneralPositionSet (tStarGraph r a) (S : Set _) ∧ S.card = k}
    | .inl (.inl S) => ⟨S.1, (hiff S.2.2).mpr (Or.inl S.2.1), S.2.2⟩
    | .inl (.inr S) => ⟨S.1, (hiff S.2.2).mpr (Or.inr (Or.inl S.2.1)), S.2.2⟩
    | .inr (.inl S) => ⟨S.1, (hiff S.2.2).mpr (Or.inr (Or.inr (Or.inl S.2.1))), S.2.2⟩
    | .inr (.inr (.inl S)) =>
        ⟨S.1, (hiff S.2.2).mpr (Or.inr (Or.inr (Or.inr (Or.inl S.2.1)))), S.2.2⟩
    | .inr (.inr (.inr S)) =>
        ⟨S.1, (hiff S.2.2).mpr (Or.inr (Or.inr (Or.inr (Or.inr S.2.1)))), S.2.2⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, fun S ↦ ?_⟩
    · rintro ((⟨S, h, hc⟩ | ⟨S, h, hc⟩) | (⟨S, h, hc⟩ | (⟨S, h, hc⟩ | ⟨S, h, hc⟩)))
        ((⟨T, h', hc'⟩ | ⟨T, h', hc'⟩) | (⟨T, h', hc'⟩ | (⟨T, h', hc'⟩ | ⟨T, h', hc'⟩))) heq
      all_goals
        dsimp only [g] at heq; obtain rfl : S = T := congrArg Subtype.val heq
      all_goals try rfl
      all_goals
        try replace h := hP h
        try replace h := hL h
        try replace h := hC h
        try replace h := hB3s h
        try replace h := hB4s h
        try replace h' := hP h'
        try replace h' := hL h'
        try replace h' := hC h'
        try replace h' := hB3s h'
        try replace h' := hB4s h'
        omega
    · rcases (hiff S.2.2).mp S.2.1 with h | h | h | h | h
      · exact ⟨.inl (.inl ⟨S.1, h, S.2.2⟩), rfl⟩
      · exact ⟨.inl (.inr ⟨S.1, h, S.2.2⟩), rfl⟩
      · exact ⟨.inr (.inl ⟨S.1, h, S.2.2⟩), rfl⟩
      · exact ⟨.inr (.inr (.inl ⟨S.1, h, S.2.2⟩)), rfl⟩
      · exact ⟨.inr (.inr (.inr ⟨S.1, h, S.2.2⟩)), rfl⟩
  have hB3 : Nat.card B3 = if k = 3 then 2 * a * (a - 1) * r.choose 2 else 0 := by
    split_ifs with hk3
    · subst hk3
      have e3 : B3 ≃ {S : Finset (Fin a × Fin r) // IsBoxThree S} :=
        ⟨fun S ↦ ⟨S.1, S.2.1⟩, fun S ↦ ⟨S.1, S.2, (hB3s S.2).2.2⟩,
          fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
      rw [Nat.card_congr e3, card_boxThree]
    · exact @Nat.card_of_isEmpty B3 ⟨fun S ↦ hk3 (S.2.2.symm.trans (hB3s S.2.1).2.2)⟩
  have hB4 : Nat.card B4 = if k = 4 then a.choose 2 * r.choose 2 else 0 := by
    split_ifs with hk4
    · subst hk4
      have e4 : B4 ≃ {S : Finset (Fin a × Fin r) // IsBoxFour S} :=
        ⟨fun S ↦ ⟨S.1, S.2.1⟩, fun S ↦ ⟨S.1, S.2, (hB4s S.2).2.2⟩,
          fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
      rw [Nat.card_congr e4, card_boxFour]
    · exact @Nat.card_of_isEmpty B4 ⟨fun S ↦ hk4 (S.2.2.symm.trans (hB4s S.2.1).2.2)⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sum, Nat.card_sum, Nat.card_sum,
    Nat.card_sum, card_singlePart (by omega), card_singleLabel (by omega),
    card_tStarClique, hB3, hB4]
  ring

/-- Exact general position polynomial of `tStarGraph r a` when `3 ≤ r` and `3 ≤ a`. -/
theorem generalPositionPoly_tStarGraph_ge_three {r a : ℕ} (hr : 3 ≤ r) (ha : 3 ≤ a) :
    generalPositionPoly (tStarGraph r a) =
      1 + ((r * a : ℕ) : ℤ) • Polynomial.X +
        (((r * a).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((2 * a * (a - 1) * r.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 3 +
        ((a.choose 2 * r.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 4 +
        ∑ k ∈ Finset.Icc 3 (max r a),
          ((a * r.choose k + r * a.choose k +
            k.factorial * a.choose k * r.choose k : ℕ) : ℤ) • Polynomial.X ^ k := by
  ext k
  have hsum := sum_Icc_smul_X_pow_coeff (a := 3) (b := max r a)
    (fun j ↦
      ((a * r.choose j + r * a.choose j + j.factorial * a.choose j * r.choose j : ℕ) : ℤ))
    (fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_max_left r a) hj),
        Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_max_right r a) hj)]
      simp) k
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, hsum]
  rcases k with _ | _ | _ | _ | _ | k
  · simp
  · simp [mul_comm r a]
  · simp [mul_comm r a]
  · rw [generalPositionPoly_coeff, card_gp_tStar_ge_three hr ha (by omega)]
    simp [Nat.cast_add]; ring
  · rw [generalPositionPoly_coeff, card_gp_tStar_ge_three hr ha (by omega)]
    simp [Nat.cast_add]; ring
  · rw [generalPositionPoly_coeff, card_gp_tStar_ge_three hr ha (by omega)]; simp [Nat.cast_add]

end LargeTStar

/-! ### Disproofs of the Paper's Literal `T*(r, a)` Formula and Table 2 -/

section LiteralDisproofs

private lemma sum_Icc_succ_top {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b + 1)
    (f : ℕ → M) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have h : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

/-- Candidate polynomial in `(r, a)` with constant through quartic terms `1`, `r * a`,
`(r * a).choose 2`, `2 * a * (a - 1) * r.choose 2`, `a.choose 2 * r.choose 2` plus
`∑ k ∈ Icc 3 (max r a), (a * r.choose k + r ^ k * a.choose k) X ^ k`. -/
noncomputable def paperTStarPoly (r a : ℕ) : Polynomial ℤ :=
  1 + ((r * a : ℕ) : ℤ) • Polynomial.X + (((r * a).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
    ((2 * a * (a - 1) * r.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 3 +
    ((a.choose 2 * r.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 4 +
    ∑ k ∈ Finset.Icc 3 (max r a),
      ((a * r.choose k + r ^ k * a.choose k : ℕ) : ℤ) • Polynomial.X ^ k

/-- Definitional unfolding of the candidate `T*(r, a)` polynomial expression. -/
theorem paperTStarPoly_def (r a : ℕ) :
    paperTStarPoly r a =
      1 + ((r * a : ℕ) : ℤ) • Polynomial.X + (((r * a).choose 2 : ℕ) : ℤ) • Polynomial.X ^ 2 +
        ((2 * a * (a - 1) * r.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 3 +
        ((a.choose 2 * r.choose 2 : ℕ) : ℤ) • Polynomial.X ^ 4 +
        ∑ k ∈ Finset.Icc 3 (max r a),
          ((a * r.choose k + r ^ k * a.choose k : ℕ) : ℤ) • Polynomial.X ^ k := by rfl

private lemma paperTStarPoly_coeff (r a k : ℕ) :
    (paperTStarPoly r a).coeff k =
      (if k = 0 then 1 else 0) +
      (if k = 1 then ((r * a : ℕ) : ℤ) else 0) +
      (if k = 2 then (((r * a).choose 2 : ℕ) : ℤ) else 0) +
      (if k = 3 then ((2 * a * (a - 1) * r.choose 2 : ℕ) : ℤ) else 0) +
      (if k = 4 then ((a.choose 2 * r.choose 2 : ℕ) : ℤ) else 0) +
      (if 3 ≤ k then ((a * r.choose k + r ^ k * a.choose k : ℕ) : ℤ) else 0) := by
  have hsum := sum_Icc_smul_X_pow_coeff (a := 3) (b := max r a)
    (fun j ↦ ((a * r.choose j + r ^ j * a.choose j : ℕ) : ℤ))
    (fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_max_left r a) hj),
        Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_max_right r a) hj)]
      simp) k
  rw [paperTStarPoly_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, hsum]
  rcases lt_or_ge k 5 with hk | hk
  · interval_cases k <;> simp
  · simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show 1 ≠ k by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega, show 3 ≤ k by omega]

private lemma ne_of_coeff_ne {P Q : Polynomial ℤ} {k : ℕ} (h : P.coeff k ≠ Q.coeff k) :
    P ≠ Q := fun heq ↦ h (congrArg (fun R : Polynomial ℤ ↦ R.coeff k) heq)

/-- Exact general position polynomial of `T*(3, 2)`: `1 + 6x + 15x^2 + 2x^3`. -/
theorem generalPositionPoly_tStarGraph_3_2 :
    generalPositionPoly (tStarGraph 3 2) =
      1 + (6 : ℤ) • Polynomial.X + (15 : ℤ) • Polynomial.X ^ 2 + (2 : ℤ) • Polynomial.X ^ 3 := by
  rw [generalPositionPoly_tStarGraph_two (by decide : 3 ≤ 3), Finset.Icc_self,
    Finset.sum_singleton]
  simp only [show (2 * 3 : ℕ) = 6 by decide, show (6 : ℕ).choose 2 = 15 by decide,
    show (3 : ℕ).choose 3 = 1 by decide]
  norm_num

/-- At `(r, a) = (3, 2)`, `generalPositionPoly (tStarGraph 3 2)` has cubic and quartic
coefficients `2` and `0`, whereas the candidate `T*(3, 2)` polynomial has coefficients `14`
and `3`, so the two polynomials are unequal. -/
theorem generalPositionPoly_tStarGraph_3_2_ne_paper :
    (generalPositionPoly (tStarGraph 3 2)).coeff 3 = 2 ∧
      (paperTStarPoly 3 2).coeff 3 = 14 ∧
      (generalPositionPoly (tStarGraph 3 2)).coeff 4 = 0 ∧
      (paperTStarPoly 3 2).coeff 4 = 3 ∧
      generalPositionPoly (tStarGraph 3 2) ≠ paperTStarPoly 3 2 := by
  have h1 : (generalPositionPoly (tStarGraph 3 2)).coeff 3 = 2 := by
    rw [generalPositionPoly_tStarGraph_3_2]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  have h2 : (paperTStarPoly 3 2).coeff 3 = 14 := by rw [paperTStarPoly_coeff]; norm_num
  refine ⟨h1, h2, ?_, ?_, ne_of_coeff_ne (k := 3) (by omega)⟩
  · rw [generalPositionPoly_tStarGraph_3_2]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [paperTStarPoly_coeff]; norm_num [show (2 : ℕ).choose 4 = 0 by decide]

/-- Exact general position polynomial of `T*(3, 3)`: `1 + 9x + 36x^2 + 48x^3 + 9x^4`. -/
theorem generalPositionPoly_tStarGraph_3_3 :
    generalPositionPoly (tStarGraph 3 3) =
      1 + (9 : ℤ) • Polynomial.X + (36 : ℤ) • Polynomial.X ^ 2 +
        (48 : ℤ) • Polynomial.X ^ 3 + (9 : ℤ) • Polynomial.X ^ 4 := by
  rw [generalPositionPoly_tStarGraph_ge_three (by decide : 3 ≤ 3) (by decide : 3 ≤ 3),
    show max 3 3 = 3 from rfl, Finset.Icc_self, Finset.sum_singleton]
  simp only [show (3 * 3 : ℕ) = 9 by decide, show (9 : ℕ).choose 2 = 36 by decide,
    show 2 * 3 * (3 - 1) * (3 : ℕ).choose 2 = 36 by decide,
    show (3 : ℕ).choose 2 * (3 : ℕ).choose 2 = 9 by decide,
    show 3 * (3 : ℕ).choose 3 + 3 * (3 : ℕ).choose 3 +
      (3 : ℕ).factorial * (3 : ℕ).choose 3 * (3 : ℕ).choose 3 = 12 by decide]
  ext k; rcases k with _ | _ | _ | _ | _ | k <;> simp; ring

/-- At `(r, a) = (3, 3)`, `generalPositionPoly (tStarGraph 3 3)` has cubic coefficient `48`,
whereas the candidate `T*(3, 3)` polynomial has cubic coefficient `66`, so they are unequal. -/
theorem generalPositionPoly_tStarGraph_3_3_ne_paper :
    (generalPositionPoly (tStarGraph 3 3)).coeff 3 = 48 ∧
      (paperTStarPoly 3 3).coeff 3 = 66 ∧
      generalPositionPoly (tStarGraph 3 3) ≠ paperTStarPoly 3 3 := by
  have h1 : (generalPositionPoly (tStarGraph 3 3)).coeff 3 = 48 := by
    rw [generalPositionPoly_tStarGraph_3_3]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  have h2 : (paperTStarPoly 3 3).coeff 3 = 66 := by rw [paperTStarPoly_coeff]; norm_num
  exact ⟨h1, h2, ne_of_coeff_ne (k := 3) (by omega)⟩

/-- Exact general position polynomial of `T*(8, 2)`. -/
theorem generalPositionPoly_tStarGraph_8_2 :
    generalPositionPoly (tStarGraph 8 2) =
      1 + (16 : ℤ) • Polynomial.X + (120 : ℤ) • Polynomial.X ^ 2 +
        (112 : ℤ) • Polynomial.X ^ 3 + (140 : ℤ) • Polynomial.X ^ 4 +
        (112 : ℤ) • Polynomial.X ^ 5 + (56 : ℤ) • Polynomial.X ^ 6 +
        (16 : ℤ) • Polynomial.X ^ 7 + (2 : ℤ) • Polynomial.X ^ 8 := by
  rw [generalPositionPoly_tStarGraph_two (by decide : 3 ≤ 8), sum_Icc_succ_top (by decide),
    sum_Icc_succ_top (by decide), sum_Icc_succ_top (by decide), sum_Icc_succ_top (by decide),
    sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
  simp only [show (16 : ℕ).choose 2 = 120 by decide, show (8 : ℕ).choose 3 = 56 by decide,
    show (8 : ℕ).choose 4 = 70 by decide, show (8 : ℕ).choose 5 = 56 by decide,
    show (8 : ℕ).choose 6 = 28 by decide, show (8 : ℕ).choose 7 = 8 by decide,
    show (8 : ℕ).choose 8 = 1 by decide]
  norm_num; ring

/-- At `(r, a) = (8, 2)`, `generalPositionPoly (tStarGraph 8 2)` has cubic and quartic
coefficients `112` and `140`, whereas the candidate `T*(8, 2)` polynomial has coefficients `224`
and `168`, so the two polynomials are unequal. -/
theorem generalPositionPoly_tStarGraph_8_2_ne_paper :
    (generalPositionPoly (tStarGraph 8 2)).coeff 3 = 112 ∧
      (paperTStarPoly 8 2).coeff 3 = 224 ∧
      (generalPositionPoly (tStarGraph 8 2)).coeff 4 = 140 ∧
      (paperTStarPoly 8 2).coeff 4 = 168 ∧
      generalPositionPoly (tStarGraph 8 2) ≠ paperTStarPoly 8 2 := by
  have h1 : (generalPositionPoly (tStarGraph 8 2)).coeff 3 = 112 := by
    rw [generalPositionPoly_tStarGraph_8_2]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  have h2 : (paperTStarPoly 8 2).coeff 3 = 224 := by
    rw [paperTStarPoly_coeff]
    norm_num [show (8 : ℕ).choose 2 = 28 by decide, show (8 : ℕ).choose 3 = 56 by decide]
  refine ⟨h1, h2, ?_, ?_, ne_of_coeff_ne (k := 3) (by omega)⟩
  · rw [generalPositionPoly_tStarGraph_8_2]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [paperTStarPoly_coeff]
    norm_num [show (8 : ℕ).choose 2 = 28 by decide, show (8 : ℕ).choose 4 = 70 by decide,
      show (2 : ℕ).choose 4 = 0 by decide]

end LiteralDisproofs

/-! ### Disproof, Non-Vacuity, and Sharp Repair of Proposition 4.3 (`prop:T*-unimodal-partial`) -/

section Prop43Unimodal

private lemma choose_two_int (m : ℕ) : (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  rcases m with _ | k
  · simp
  · have h := congrArg (Nat.cast (R := ℤ)) (two_mul_choose_two (k + 1))
    push_cast at h ⊢; linear_combination h

private lemma choose_three_int {r : ℕ} (hr : 2 ≤ r) :
    (6 : ℤ) * (r.choose 3 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose r 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
    show Nat.factorial 3 = 6 by decide] at hd
  have hz := congrArg (Nat.cast (R := ℤ)) hd.symm
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_sub (by omega : 2 ≤ r)] at hz; push_cast at hz ⊢; linear_combination hz

private lemma choose_four_int {r : ℕ} (hr : 3 ≤ r) :
    (24 : ℤ) * (r.choose 4 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3) := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose r 4
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_one, show Nat.factorial 4 = 24 by decide] at hd
  have hz := congrArg (Nat.cast (R := ℤ)) hd.symm
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 3 ≤ r)] at hz
  push_cast at hz ⊢; linear_combination hz

private lemma choose_five_int {r : ℕ} (hr : 4 ≤ r) :
    (120 : ℤ) * (r.choose 5 : ℤ) =
      (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3) * ((r : ℤ) - 4) := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose r 5
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_one, show Nat.factorial 5 = 120 by decide] at hd
  have hz := congrArg (Nat.cast (R := ℤ)) hd.symm
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r),
    Nat.cast_sub (by omega : 3 ≤ r), Nat.cast_sub (by omega : 4 ≤ r)] at hz
  push_cast at hz ⊢; linear_combination hz

private lemma not_isUnimodal_of_valley {P : Polynomial ℤ} {k : ℕ}
    (h1 : P.coeff (k + 1) < P.coeff k) (h2 : P.coeff (k + 1) < P.coeff (k + 2)) :
    ¬ IsUnimodal P := by
  rw [isUnimodal_iff]
  rintro ⟨m, hinc, hdec⟩
  rcases le_or_gt m (k + 1) with hm | hm
  · exact absurd (hdec (k + 1) hm) (not_le_of_gt h2)
  · exact absurd (hinc k (Nat.lt_of_succ_lt hm)) (not_le_of_gt h1)

/-- The general position polynomial of `tStarGraph 8 2` is not unimodal (its degree-`2`, `3`,
and `4` coefficients satisfy `120 > 112 < 140`). -/
theorem not_isUnimodal_tStarGraph_8_2 : ¬ IsUnimodal (generalPositionPoly (tStarGraph 8 2)) := by
  apply not_isUnimodal_of_valley (k := 2)
  · rw [generalPositionPoly_tStarGraph_8_2]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [generalPositionPoly_tStarGraph_8_2]; simp [Polynomial.coeff_one, Polynomial.coeff_X]

private lemma choose_le_choose_succ_of_lt_half {n i : ℕ} (hi : i < n / 2) :
    n.choose i ≤ n.choose (i + 1) := by
  have h1 : n.choose i * (i + 1) ≤ n.choose i * (n - i) := Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.choose_succ_right_eq] at h1; exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos i)

private lemma choose_succ_le_choose_of_half_le {n i : ℕ} (hi : n / 2 ≤ i) :
    n.choose (i + 1) ≤ n.choose i := by
  rcases lt_or_ge n (i + 1) with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
  · have h1 : n.choose (i + 1) * (i + 1) ≤ n.choose i * (i + 1) := by
      rw [Nat.choose_succ_right_eq]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos i)

private lemma tStarGraph_two_coeff_ge_three {r k : ℕ} (hr : 3 ≤ r) (hk : 3 ≤ k) :
    (generalPositionPoly (tStarGraph r 2)).coeff k = ((2 * r.choose k : ℕ) : ℤ) := by
  rw [tStarGraph_two_coeff hr]; simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]

/-- For every `r : ℕ`, `generalPositionPoly (tStarGraph r 1)` is unimodal. -/
theorem isUnimodal_tStarGraph_one (r : ℕ) :
    IsUnimodal (generalPositionPoly (tStarGraph r 1)) := by
  rw [generalPositionPoly_tStarGraph_one]; exact isUnimodal_one_add_X_pow r

/-- For `r : ℕ`, `generalPositionPoly (tStarGraph r 2)` is unimodal if and only if `r ≠ 8`. -/
theorem isUnimodal_tStarGraph_two_iff (r : ℕ) :
    IsUnimodal (generalPositionPoly (tStarGraph r 2)) ↔ r ≠ 8 := by
  refine ⟨fun h heq ↦ not_isUnimodal_tStarGraph_8_2 (heq ▸ h), fun hne8 ↦ ?_⟩
  rcases lt_trichotomy r 2 with hr2 | rfl | hr3
  · rw [(tStarGraph_two_eq_bot_iff r).mpr (by omega), generalPositionPoly_bot_eq,
      Nat.card_prod, Nat.card_fin, Nat.card_fin]
    exact isUnimodal_one_add_X_pow (2 * r)
  · rw [generalPositionPoly_tStarGraph_two_two]; exact isUnimodal_one_add_X_pow 4
  · have h2c : (2 * (r : ℤ)) ≤ ((2 * r).choose 2 : ℤ) := by
      have hc := choose_two_int (2 * r); have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr3
      push_cast at hc ⊢; nlinarith
    rcases lt_or_ge r 8 with hr8 | hr8
    · rw [isUnimodal_iff]; refine ⟨2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · simp only [tStarGraph_two_coeff hr3]
        interval_cases i <;> [ (norm_num; omega); (norm_num; exact_mod_cast h2c) ]
      · rcases eq_or_ne i 2 with rfl | hi2
        · simp only [tStarGraph_two_coeff hr3]; norm_num
          have h2a := choose_two_int (2 * r); have h3b := choose_three_int (by omega : 2 ≤ r)
          have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr3
          have hr'' : (r : ℤ) ≤ 7 := by exact_mod_cast (by omega : r ≤ 7)
          have hnn : 0 ≤ 2 * (r : ℤ) * ((7 - (r : ℤ)) * ((r : ℤ) - 2) + 9) :=
            mul_nonneg (by omega) (add_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
          push_cast at h2a h3b ⊢
          linarith [show (6 : ℤ) * ((2 * r).choose 2 : ℤ) - 12 * (r.choose 3 : ℤ) =
              2 * (r : ℤ) * ((7 - (r : ℤ)) * ((r : ℤ) - 2) + 9) by
            linear_combination 3 * h2a - 2 * h3b]
        · rw [tStarGraph_two_coeff_ge_three hr3 (by omega),
            tStarGraph_two_coeff_ge_three hr3 (by omega)]
          exact_mod_cast Nat.mul_le_mul_left 2 (choose_succ_le_choose_of_half_le (by omega))
    · have hr9 : 9 ≤ r := by omega
      rw [isUnimodal_iff]; refine ⟨r / 2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rcases lt_or_ge i 3 with hi3 | hi3
        · simp only [tStarGraph_two_coeff hr3]
          interval_cases i
          · norm_num; omega
          · norm_num; exact_mod_cast h2c
          · norm_num
            have h2a := choose_two_int (2 * r); have h3b := choose_three_int (by omega : 2 ≤ r)
            have hr' : (9 : ℤ) ≤ r := by exact_mod_cast hr9
            have hnn : 0 ≤ 2 * (r : ℤ) * (((r : ℤ) - 9) * (r : ℤ) + 5) :=
              mul_nonneg (by omega) (add_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
            push_cast at h2a h3b ⊢
            linarith [show (6 : ℤ) * (2 * (r.choose 3 : ℤ)) - 6 * ((2 * r).choose 2 : ℤ) =
              2 * (r : ℤ) * (((r : ℤ) - 9) * (r : ℤ) + 5) by linear_combination 2 * h3b - 3 * h2a]
        · rw [tStarGraph_two_coeff_ge_three hr3 hi3, tStarGraph_two_coeff_ge_three hr3 (by omega)]
          exact_mod_cast Nat.mul_le_mul_left 2 (choose_le_choose_succ_of_lt_half hi)
      · rw [tStarGraph_two_coeff_ge_three hr3 (by omega),
          tStarGraph_two_coeff_ge_three hr3 (by omega)]
        exact_mod_cast Nat.mul_le_mul_left 2 (choose_succ_le_choose_of_half_le hi)

/-- Witness `(r, a) = (7, 2)` satisfying `1 ≤ r`, `a = 1 ∨ a = 2`, and unimodality of
`generalPositionPoly (tStarGraph r a)`. -/
theorem prop_tStar_unimodal_nonvacuity :
    1 ≤ 7 ∧ (2 = 1 ∨ 2 = 2) ∧ IsUnimodal (generalPositionPoly (tStarGraph 7 2)) :=
  ⟨by decide, Or.inr rfl, (isUnimodal_tStarGraph_two_iff 7).mpr (by decide)⟩

end Prop43Unimodal

/-! ### Section 5 Concluding Remarks and Problems -/

section ConcludingProblems

/-- Predicate asserting that for every `n : ℕ` and graph `G : SimpleGraph (Fin n)` with unimodal
general position polynomial, `generalPositionPoly G.coronaK1` is also unimodal. -/
def CoronaUnimodalProblem : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsUnimodal (generalPositionPoly G) → IsUnimodal (generalPositionPoly G.coronaK1)

/-- Definitional unfolding of the corona unimodality predicate over finite graphs. -/
theorem coronaUnimodalProblem_def :
    CoronaUnimodalProblem =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        IsUnimodal (generalPositionPoly G) → IsUnimodal (generalPositionPoly G.coronaK1)) := by rfl

private def tStarThreeCoeff (r k : ℕ) : ℕ :=
  if k = 0 then 1
  else if k = 1 then 3 * r
  else if k = 2 then (3 * r).choose 2
  else if k = 3 then 9 * r.choose 3 + 12 * r.choose 2 + r
  else if k = 4 then 3 * r.choose 4 + 3 * r.choose 2
  else 3 * r.choose k

private lemma tStarThreeCoeff_ge_five {r k : ℕ} (hk : 5 ≤ k) :
    tStarThreeCoeff r k = 3 * r.choose k := by
  simp [tStarThreeCoeff, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
    show k ≠ 3 by omega, show k ≠ 4 by omega]

private lemma tStarGraph_three_coeff {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    (generalPositionPoly (tStarGraph r 3)).coeff k = (tStarThreeCoeff r k : ℤ) := by
  rw [generalPositionPoly_tStarGraph_ge_three hr (by decide : 3 ≤ 3)]
  have hsum := sum_Icc_smul_X_pow_coeff (a := 3) (b := max r 3)
    (fun j ↦ ((3 * r.choose j + r * (3 : ℕ).choose j +
      j.factorial * (3 : ℕ).choose j * r.choose j : ℕ) : ℤ))
    (fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_max_left r 3) hj),
        Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_max_right r 3) hj)]
      simp) k
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, smul_eq_mul, hsum]
  rcases k with _ | _ | _ | _ | _ | k
  · simp [tStarThreeCoeff]
  · simp [tStarThreeCoeff, mul_comm]
  · simp [tStarThreeCoeff, mul_comm]
  · simp [tStarThreeCoeff]; ring
  · simp [tStarThreeCoeff]; ring
  · have hc : (3 : ℕ).choose (k + 5) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [tStarThreeCoeff_ge_five (by omega)]; simp [hc]

private lemma mul_120_tStarThreeCoeff_two {r : ℕ} :
    (120 : ℤ) * (tStarThreeCoeff r 2 : ℤ) = 60 * (3 * (r : ℤ)) * (3 * (r : ℤ) - 1) := by
  simp only [tStarThreeCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  have hc := choose_two_int (3 * r); push_cast at hc ⊢; linear_combination 60 * hc

private lemma mul_120_tStarThreeCoeff_three {r : ℕ} (hr : 2 ≤ r) :
    (120 : ℤ) * (tStarThreeCoeff r 3 : ℤ) =
      180 * (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) +
        720 * (r : ℤ) * ((r : ℤ) - 1) + 120 * (r : ℤ) := by
  simp only [tStarThreeCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  have h2 := choose_two_int r; have h3 := choose_three_int hr
  push_cast at h2 h3 ⊢; linear_combination 180 * h3 + 720 * h2

private lemma mul_120_tStarThreeCoeff_four {r : ℕ} (hr : 3 ≤ r) :
    (120 : ℤ) * (tStarThreeCoeff r 4 : ℤ) =
      15 * (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3) +
        180 * (r : ℤ) * ((r : ℤ) - 1) := by
  simp only [tStarThreeCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  have h2 := choose_two_int r; have h4 := choose_four_int hr
  push_cast at h2 h4 ⊢; linear_combination 15 * h4 + 180 * h2

private lemma mul_120_tStarThreeCoeff_five {r : ℕ} (hr : 4 ≤ r) :
    (120 : ℤ) * (tStarThreeCoeff r 5 : ℤ) =
      3 * (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3) * ((r : ℤ) - 4) := by
  simp only [tStarThreeCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  have h5 := choose_five_int hr; push_cast at h5 ⊢; linear_combination 3 * h5

private lemma tStarThreeCoeff_le_succ_lt_three {r i : ℕ} (hr : 3 ≤ r) (hi : i < 3) :
    (tStarThreeCoeff r i : ℤ) ≤ tStarThreeCoeff r (i + 1) := by
  have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr
  interval_cases i
  · simp [tStarThreeCoeff]; omega
  · have h2 := mul_120_tStarThreeCoeff_two (r := r)
    have h1 : (tStarThreeCoeff r 1 : ℤ) = 3 * r := by simp [tStarThreeCoeff]
    have hnn : 0 ≤ 540 * (r : ℤ) * ((r : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    linarith [show (120 : ℤ) * (tStarThreeCoeff r 2 : ℤ) - 120 * (tStarThreeCoeff r 1 : ℤ) =
      540 * (r : ℤ) * ((r : ℤ) - 1) by rw [h2, h1]; ring]
  · have h2 := mul_120_tStarThreeCoeff_two (r := r)
    have h3 := mul_120_tStarThreeCoeff_three (by omega : 2 ≤ r)
    have hnn : 0 ≤ 60 * (r : ℤ) * (3 * (r : ℤ) * ((r : ℤ) - 2) - 1) :=
      mul_nonneg (by omega) (by nlinarith)
    linarith [show (120 : ℤ) * (tStarThreeCoeff r 3 : ℤ) - 120 * (tStarThreeCoeff r 2 : ℤ) =
      60 * (r : ℤ) * (3 * (r : ℤ) * ((r : ℤ) - 2) - 1) by rw [h2, h3]; ring]

private lemma tStarThreeCoeff_four_lt_five {r : ℕ} (hr : 11 ≤ r) :
    (tStarThreeCoeff r 4 : ℤ) < tStarThreeCoeff r 5 := by
  have hr' : (11 : ℤ) ≤ r := by exact_mod_cast hr
  have h4 := mul_120_tStarThreeCoeff_four (by omega : 3 ≤ r)
  have h5 := mul_120_tStarThreeCoeff_five (by omega : 4 ≤ r)
  have h23 : (72 : ℤ) ≤ ((r : ℤ) - 2) * ((r : ℤ) - 3) := by nlinarith
  have hpos : 0 < 3 * (r : ℤ) * ((r : ℤ) - 1) *
      (((r : ℤ) - 2) * ((r : ℤ) - 3) * ((r : ℤ) - 9) - 60) :=
    mul_pos (mul_pos (by omega) (by omega)) (by nlinarith)
  linarith [show (120 : ℤ) * (tStarThreeCoeff r 5 : ℤ) - 120 * (tStarThreeCoeff r 4 : ℤ) =
    3 * (r : ℤ) * ((r : ℤ) - 1) * (((r : ℤ) - 2) * ((r : ℤ) - 3) * ((r : ℤ) - 9) - 60)
    by rw [h4, h5]; ring]

/-- For every `r ≤ 10`, `generalPositionPoly (tStarGraph r 3)` is unimodal. -/
theorem isUnimodal_tStarGraph_three_of_le_ten {r : ℕ} (hr : r ≤ 10) :
    IsUnimodal (generalPositionPoly (tStarGraph r 3)) := by
  rcases lt_or_ge r 3 with hr3 | hr3
  · interval_cases r
    · have hbot : tStarGraph 0 3 = ⊥ := by ext ⟨_, l⟩; exact l.elim0
      rw [hbot, generalPositionPoly_bot_eq, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_zero]
      exact isUnimodal_one_add_X_pow 0
    · rw [generalPositionPoly_tStarGraph_r_one]; exact isUnimodal_one_add_X_pow 3
    · rw [generalPositionPoly_tStarGraph_comm, generalPositionPoly_tStarGraph_3_2, isUnimodal_iff]
      refine ⟨2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · interval_cases i <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
      · rcases lt_or_ge i 4 with hi4 | hi4
        · interval_cases i <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
        · simp [Polynomial.coeff_one, Polynomial.coeff_X, show i ≠ 0 by omega,
            show 1 ≠ i by omega, show i ≠ 2 by omega, show i ≠ 3 by omega,
            show i + 1 ≠ 2 by omega, show i + 1 ≠ 3 by omega]
  · have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr3
    have hr10' : (r : ℤ) ≤ 10 := by exact_mod_cast hr
    rw [isUnimodal_iff]; refine ⟨3, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [tStarGraph_three_coeff hr3]; exact tStarThreeCoeff_le_succ_lt_three hr3 hi
    · simp only [tStarGraph_three_coeff hr3]
      rcases lt_or_ge i 5 with hi5 | hi5
      · interval_cases i
        · have h3 := mul_120_tStarThreeCoeff_three (by omega : 2 ≤ r)
          have h4 := mul_120_tStarThreeCoeff_four hr3
          have hnn : 0 ≤ 15 * (r : ℤ) *
              (((r : ℤ) - 1) * ((r : ℤ) - 2) * (15 - (r : ℤ)) + (36 * (r : ℤ) - 28)) :=
            mul_nonneg (by omega)
              (add_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega))
          linarith [show (120 : ℤ) * (tStarThreeCoeff r 3 : ℤ) - 120 * (tStarThreeCoeff r 4 : ℤ) =
            15 * (r : ℤ) * (((r : ℤ) - 1) * ((r : ℤ) - 2) * (15 - (r : ℤ)) +
              (36 * (r : ℤ) - 28)) by rw [h3, h4]; ring]
        · rcases eq_or_ne r 3 with rfl | hne3
          · decide
          · have h4 := mul_120_tStarThreeCoeff_four hr3
            have h5 := mul_120_tStarThreeCoeff_five (by omega : 4 ≤ r)
            rcases eq_or_ne r 10 with rfl | hr10
            · decide
            · have : (r : ℤ) ≤ 9 := by omega
              have hnn : 0 ≤ ((15 : ℤ) - 3 * ((r : ℤ) - 4)) * (r : ℤ) * ((r : ℤ) - 1) *
                  ((r : ℤ) - 2) * ((r : ℤ) - 3) + 180 * (r : ℤ) * ((r : ℤ) - 1) :=
                add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega))
                  (by omega)) (by omega)) (by omega)) (mul_nonneg (by omega) (by omega))
              linarith [show (120 : ℤ) * (tStarThreeCoeff r 4 : ℤ) -
                  120 * (tStarThreeCoeff r 5 : ℤ) =
                ((15 : ℤ) - 3 * ((r : ℤ) - 4)) * (r : ℤ) * ((r : ℤ) - 1) *
                  ((r : ℤ) - 2) * ((r : ℤ) - 3) + 180 * (r : ℤ) * ((r : ℤ) - 1)
                by rw [h4, h5]; ring]
      · rw [tStarThreeCoeff_ge_five hi5, tStarThreeCoeff_ge_five (by omega)]
        exact_mod_cast Nat.mul_le_mul_left 3 (choose_succ_le_choose_of_half_le (by omega))

/-- For every `r` satisfying `11 ≤ r` and `r ≤ 17`, `generalPositionPoly (tStarGraph r 3)` is
not unimodal. -/
theorem not_isUnimodal_tStarGraph_three_of_mem_11_17 {r : ℕ} (h1 : 11 ≤ r) (h2 : r ≤ 17) :
    ¬ IsUnimodal (generalPositionPoly (tStarGraph r 3)) := by
  have hr3 : 3 ≤ r := by omega
  have hr' : (11 : ℤ) ≤ r := by exact_mod_cast h1
  have hr'' : (r : ℤ) ≤ 17 := by exact_mod_cast h2
  apply not_isUnimodal_of_valley (k := 3)
  · simp only [tStarGraph_three_coeff hr3]
    have h3 := mul_120_tStarThreeCoeff_three (by omega : 2 ≤ r)
    have h4 := mul_120_tStarThreeCoeff_four hr3
    have hpos : 0 < 15 * (r : ℤ) * (((r : ℤ) - 1) * ((r : ℤ) * (17 - (r : ℤ)) + 6) + 8) :=
      mul_pos (by omega) (add_pos (mul_pos (by omega) (by nlinarith)) (by omega))
    linarith [show (120 : ℤ) * (tStarThreeCoeff r 3 : ℤ) - 120 * (tStarThreeCoeff r 4 : ℤ) =
      15 * (r : ℤ) * (((r : ℤ) - 1) * ((r : ℤ) * (17 - (r : ℤ)) + 6) + 8) by rw [h3, h4]; ring]
  · simp only [tStarGraph_three_coeff hr3]; exact tStarThreeCoeff_four_lt_five h1

/-- For every `r ≥ 18`, `generalPositionPoly (tStarGraph r 3)` is unimodal. -/
theorem isUnimodal_tStarGraph_three_of_ge_18 {r : ℕ} (hr : 18 ≤ r) :
    IsUnimodal (generalPositionPoly (tStarGraph r 3)) := by
  have hr3 : 3 ≤ r := by omega
  rw [isUnimodal_iff]; refine ⟨r / 2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [tStarGraph_three_coeff hr3]
    rcases lt_or_ge i 3 with hi3 | hi3
    · exact tStarThreeCoeff_le_succ_lt_three hr3 hi3
    · rcases lt_or_ge i 5 with hi5 | hi5
      · have hr' : (18 : ℤ) ≤ r := by exact_mod_cast hr
        interval_cases i
        · have h3 := mul_120_tStarThreeCoeff_three (by omega : 2 ≤ r)
          have h4 := mul_120_tStarThreeCoeff_four hr3
          have hpos : 0 ≤ 15 * (r : ℤ) * ((r : ℤ) ^ 2 * ((r : ℤ) - 18) + (11 * (r : ℤ) - 2)) :=
            mul_nonneg (by omega) (add_nonneg (mul_nonneg (sq_nonneg _) (by omega)) (by omega))
          linarith [show (120 : ℤ) * (tStarThreeCoeff r 4 : ℤ) - 120 * (tStarThreeCoeff r 3 : ℤ) =
            15 * (r : ℤ) * ((r : ℤ) ^ 2 * ((r : ℤ) - 18) + (11 * (r : ℤ) - 2))
            by rw [h3, h4]; ring]
        · exact le_of_lt (tStarThreeCoeff_four_lt_five (by omega))
      · rw [tStarThreeCoeff_ge_five hi5, tStarThreeCoeff_ge_five (by omega)]
        exact_mod_cast Nat.mul_le_mul_left 3 (choose_le_choose_succ_of_lt_half hi)
  · simp only [tStarGraph_three_coeff hr3]
    rw [tStarThreeCoeff_ge_five (by omega), tStarThreeCoeff_ge_five (by omega)]
    exact_mod_cast Nat.mul_le_mul_left 3 (choose_succ_le_choose_of_half_le hi)

end ConcludingProblems

end Papers.arxiv_2401_05696
