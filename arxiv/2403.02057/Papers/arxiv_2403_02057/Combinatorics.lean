module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Shiguang Feng, Lvzhou Li,
   "Revisiting fixed-point quantum search: proof of the quasi-Chebyshev lemma",
   arXiv:2403.02057, https://arxiv.org/abs/2403.02057, DOI:
   https://doi.org/10.1007/s11704-025-50626-3. Original paper copyright (c) 2024–2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2403_02057.Defs
import Papers.arxiv_2403_02057.TangentSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Interpretations and Coefficient Comparison (Lemmas 5–8)

This module proves Section 4.2 of Guanzhong Li, Shiguang Feng, and Lvzhou Li (`arXiv:2403.02057`),
relating $N_L^\gamma(x)$ and $\gamma^L T_L(x/\gamma)$ via tilings of the cyclic $L$-star and
comparing their weights via Lemma 9:

## Main results

* `Papers.arxiv_2403_02057.num_eval_eq_sum_lineTilingWeight`: Claim (Section 4.2.1), showing
  $N_n^\gamma(x)$ equals the total weight of all tilings on the $n$-line.
* `Papers.arxiv_2403_02057.num_eval_eq_sum_modifiedStarTilingWeight`: Lemma 6 (`lem:combi_Nx`),
  showing $N_L^\gamma(x)$ equals the total weight of all modified tilings on the $L$-star.
* `Papers.arxiv_2403_02057.two_mul_num_eval_eq_sum_starTilingWeight`: Lemma 5 (`lem:combi_2Nx`),
  showing $2 N_L^\gamma(x)$ equals the total weight of all tilings on the $L$-star.
* `Papers.arxiv_2403_02057.two_mul_pow_chebyshevT_eq_sum_starTilingWeight`: Lemma 7
  (`lem:combi_Tgamma`), giving the $L$-star tiling interpretation of $2\gamma^L T_L(x/\gamma)$.
* `Papers.arxiv_2403_02057.sum_typeAWeight_eq_sum_typeBWeight`: Lemma 8 (`lem:compare_w`),
  equating total weights of type A and type B tilings with a fixed number of dominos.
* `Papers.arxiv_2403_02057.quasiChebyshevNum_eval_eq_pow_mul_chebyshevT`: Eq. (41) (`eq:final_N`),
  establishing $N_L^\gamma(x) = \gamma^L T_L(x/\gamma)$ for $\gamma \in (0, 1]$.
-/

public section

namespace Papers.arxiv_2403_02057

open Polynomial

/-! ### Cardinality and Reflection Properties of `StarTiling` -/

/-- Every tiling on the $L$-star partitions the $L$ positions into squares and disjoint
2-position dominos, so `T.squares.card + 2 * T.dominos.card = L`. -/
theorem StarTiling.card_squares_add_two_mul_card_dominos {L : ℕ} [NeZero L] (T : StarTiling L) :
    T.squares.card + 2 * T.dominos.card = L := by
  let lowers : Finset (ZMod L) := T.dominos.image (· - 1)
  have hlow_card : lowers.card = T.dominos.card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)
  have hdisj_dl : Disjoint T.dominos lowers := by
    rw [Finset.disjoint_left]
    intro p hp hpl
    rcases Finset.mem_image.mp hpl with ⟨d, hd, rfl⟩
    exact T.disjoint_pred d hd hp
  have hdisj_sd : Disjoint T.squares (T.dominos ∪ lowers) := by
    rw [Finset.disjoint_left]
    intro p hp hpu
    rw [StarTiling.mem_squares_iff] at hp
    rcases Finset.mem_union.mp hpu with hpd | hpl
    · exact hp.1 hpd
    · rcases Finset.mem_image.mp hpl with ⟨d, hd, rfl⟩
      have hdd : d - 1 + 1 = d := by ring
      rw [hdd] at hp
      exact hp.2 hd
  have hunion : T.squares ∪ (T.dominos ∪ lowers) = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hp : p ∈ T.dominos
    · exact Or.inr (Or.inl hp)
    · by_cases hp1 : p + 1 ∈ T.dominos
      · refine Or.inr (Or.inr (Finset.mem_image.mpr ⟨p + 1, hp1, ?_⟩))
        ring
      · exact Or.inl ((StarTiling.mem_squares_iff T p).mpr ⟨hp, hp1⟩)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj_sd, Finset.card_union_of_disjoint hdisj_dl,
    hlow_card, Finset.card_univ, ZMod.card] at hcard
  omega

/-- Reflection preserves the number of dominos of a star tiling. -/
@[simp]
theorem StarTiling.card_reflect_dominos {L : ℕ} (T : StarTiling L) :
    T.reflect.dominos.card = T.dominos.card := by
  rw [StarTiling.reflect_dominos]
  refine Finset.card_image_of_injective _ fun a b hab ↦ ?_
  have h1 : -a = -b := add_left_cancel (a := (1 : ZMod L)) (by
    calc 1 + -a = 1 - a := by ring
      _ = 1 - b := hab
      _ = 1 + -b := by ring)
  exact neg_inj.mp h1

/-- Reflection preserves the number of squares of a star tiling. -/
@[simp]
theorem StarTiling.card_reflect_squares {L : ℕ} [NeZero L] (T : StarTiling L) :
    T.reflect.squares.card = T.squares.card := by
  have h1 := T.card_squares_add_two_mul_card_dominos
  have h2 := T.reflect.card_squares_add_two_mul_card_dominos
  rw [StarTiling.card_reflect_dominos] at h2
  omega

/-- Reflection preserves each domino weight $-(1 - i t_d)(1 + i t_{d-1})$. -/
theorem starDominoWeight_reflect (l : ℕ) (γ : ℝ) (d : ZMod (2 * l + 1)) :
    starDominoWeight l γ (1 - d) = starDominoWeight l γ d := by
  rw [starDominoWeight_eq, starDominoWeight_eq]
  have h1 : (1 - d : ZMod (2 * l + 1)) = -(d - 1) := by ring
  have h2 : (1 - d - 1 : ZMod (2 * l + 1)) = -d := by ring
  rw [h2, h1, scaledTanZMod_neg, scaledTanZMod_neg]
  push_cast
  ring

/-- Reflection preserves the star tiling weight (Lemma 5 of `arXiv:2403.02057`). -/
theorem starTilingWeight_reflect (l : ℕ) (γ : ℝ) (x : ℂ) (T : StarTiling (2 * l + 1)) :
    starTilingWeight l γ x T.reflect = starTilingWeight l γ x T := by
  rw [starTilingWeight_eq, starTilingWeight_eq, StarTiling.card_reflect_squares,
    StarTiling.reflect_dominos]
  congr 1
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun d _ ↦ starDominoWeight_reflect l γ d
  · intro a _ b _ hab
    have h1 : -a = -b := add_left_cancel (a := (1 : ZMod (2 * l + 1))) (by
      calc 1 + -a = 1 - a := by ring
        _ = 1 - b := hab
        _ = 1 + -b := by ring)
    exact neg_inj.mp h1

/-! ### Claim (Section 4.2.1): $n$-Line Tiling Interpretation of $N_n^\gamma(x)$ -/

private theorem lineTiling_zero_unique (T : LineTiling 0) : T = ⟨∅, by simp, by simp⟩ := by
  ext d
  simp only [Finset.notMem_empty, iff_false]
  intro hd
  have := (T.mem_Ico d hd).2
  omega

private theorem lineTiling_one_unique (T : LineTiling 1) : T = ⟨∅, by simp, by simp⟩ := by
  ext d
  simp only [Finset.notMem_empty, iff_false]
  intro hd
  have := T.mem_Ico d hd
  omega

/-- Claim (Section 4.2.1 of `arXiv:2403.02057`): for every $n \in \mathbb{N}$, $N_n^\gamma(x)$
equals the sum of the weights of all tilings on the $n$-line. -/
theorem num_eval_eq_sum_lineTilingWeight (l : ℕ) (γ : ℝ) (x : ℂ) (n : ℕ) :
    (quasiChebyshevNum l γ n).eval x = ∑ T : LineTiling n, lineTilingWeight l γ x T := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      let T₀ : LineTiling 0 := ⟨∅, by simp, by simp⟩
      have hU : (Finset.univ : Finset (LineTiling 0)) = {T₀} := by
        ext T
        simp [lineTiling_zero_unique T, T₀]
      rw [quasiChebyshevNum_zero, Polynomial.eval_one, hU, Finset.sum_singleton,
        lineTilingWeight_eq]
      have hsq : T₀.squares = ∅ := by
        ext p; simp [LineTiling.mem_squares_iff]
      simp [hsq, T₀]
    | 1 =>
      let T₁ : LineTiling 1 := ⟨∅, by simp, by simp⟩
      have hU : (Finset.univ : Finset (LineTiling 1)) = {T₁} := by
        ext T
        simp [lineTiling_one_unique T, T₁]
      rw [quasiChebyshevNum_one, Polynomial.eval_X, hU, Finset.sum_singleton,
        lineTilingWeight_eq]
      have hsq : T₁.squares = {0} := by
        ext p
        simp only [LineTiling.mem_squares_iff, Finset.mem_singleton, T₁, Finset.notMem_empty,
          not_false_eq_true, and_true]
        omega
      simp [hsq, T₁]
    | m + 2 =>
      rw [quasiChebyshevNum_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      -- Split tilings of the (m+2)-line according to whether position m+1 is a domino endpoint.
      let S_sq : Finset (LineTiling (m + 2)) :=
        Finset.univ.filter fun T ↦ m + 1 ∉ T.dominos
      let S_dom : Finset (LineTiling (m + 2)) :=
        Finset.univ.filter fun T ↦ m + 1 ∈ T.dominos
      have hsplit : ∑ T : LineTiling (m + 2), lineTilingWeight l γ x T =
          (∑ T ∈ S_sq, lineTilingWeight l γ x T) + (∑ T ∈ S_dom, lineTilingWeight l γ x T) := by
        have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (LineTiling (m + 2)))
          (fun T ↦ m + 1 ∈ T.dominos) (fun T ↦ lineTilingWeight l γ x T)
        rw [add_comm] at h
        exact h.symm
      -- Branch 1: square at m+1 bijects with LineTiling (m+1), multiplying weight by 2*x.
      have hbr1 : ∑ T ∈ S_sq, lineTilingWeight l γ x T =
          (2 * x) * ∑ T : LineTiling (m + 1), lineTilingWeight l γ x T := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun T : LineTiling (m + 2) ↦
            ⟨T.dominos.erase (m + 1), ?_, ?_⟩) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_erase] at hd
          have hI := T.mem_Ico d hd.2
          omega
        · intro d hd hpred
          rw [Finset.mem_erase] at hd hpred
          exact T.disjoint_pred d hd.2 hpred.2
        · intro _ _; exact Finset.mem_univ _
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 : m + 1 ∉ T₁.dominos := (Finset.mem_filter.mp hT₁).2
          have h2 : m + 1 ∉ T₂.dominos := (Finset.mem_filter.mp hT₂).2
          have hd := congrArg LineTiling.dominos heq
          dsimp only at hd
          rw [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2] at hd
          exact LineTiling.ext hd
        · intro T' _
          let T : LineTiling (m + 2) :=
            ⟨T'.dominos, fun d hd ↦ ⟨(T'.mem_Ico d hd).1, by have := (T'.mem_Ico d hd).2; omega⟩,
              T'.disjoint_pred⟩
          have hm1 : m + 1 ∉ T'.dominos := fun h ↦ by have := (T'.mem_Ico (m + 1) h).2; omega
          refine ⟨T, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩), ?_⟩
          ext d
          simp [T, Finset.erase_eq_of_notMem hm1]
        · intro T hT
          have hm1 : m + 1 ∉ T.dominos := (Finset.mem_filter.mp hT).2
          set T' : LineTiling (m + 1) :=
            ⟨T.dominos.erase (m + 1),
              fun d hd ↦ by
                rw [Finset.mem_erase] at hd
                have hI := T.mem_Ico d hd.2
                omega,
              fun d hd hpred ↦ by
                rw [Finset.mem_erase] at hd hpred
                exact T.disjoint_pred d hd.2 hpred.2⟩
          have hdom : T'.dominos = T.dominos := Finset.erase_eq_of_notMem hm1
          have hsq : T.squares = insert (m + 1) T'.squares := by
            ext p
            simp only [LineTiling.mem_squares_iff, Finset.mem_insert, hdom]
            constructor
            · rintro ⟨hp, hp1, hp2⟩
              by_cases hpm : p = m + 1
              · exact Or.inl hpm
              · exact Or.inr ⟨by omega, hp1, hp2⟩
            · rintro (rfl | ⟨hp, hp1, hp2⟩)
              · refine ⟨by omega, hm1, fun h ↦ ?_⟩
                have := (T.mem_Ico (m + 2) h).2
                omega
              · exact ⟨by omega, hp1, hp2⟩
          have hm1_not_sq : m + 1 ∉ T'.squares := by
            simp [LineTiling.mem_squares_iff]
          rw [lineTilingWeight_eq, lineTilingWeight_eq, hsq, Finset.prod_insert hm1_not_sq, hdom]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          ring
      -- Branch 2: domino at ⟨m+1, m⟩ bijects with LineTiling m.
      have hbr2 : ∑ T ∈ S_dom, lineTilingWeight l γ x T =
          lineDominoWeight l γ (m + 1) * ∑ T : LineTiling m, lineTilingWeight l γ x T := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun T : LineTiling (m + 2) ↦
            ⟨(T.dominos.erase (m + 1)).erase m, ?_, ?_⟩) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_erase, Finset.mem_erase] at hd
          have hI := T.mem_Ico d hd.2.2
          omega
        · intro d hd hpred
          rw [Finset.mem_erase, Finset.mem_erase] at hd hpred
          exact T.disjoint_pred d hd.2.2 hpred.2.2
        · intro _ _; exact Finset.mem_univ _
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1 : m + 1 ∈ T₁.dominos := (Finset.mem_filter.mp hT₁).2
          have h2 : m + 1 ∈ T₂.dominos := (Finset.mem_filter.mp hT₂).2
          have hm1 : m ∉ T₁.dominos := T₁.disjoint_pred (m + 1) h1
          have hm2 : m ∉ T₂.dominos := T₂.disjoint_pred (m + 1) h2
          have hm1' : m ∉ T₁.dominos.erase (m + 1) := fun h ↦ hm1 (Finset.mem_of_mem_erase h)
          have hm2' : m ∉ T₂.dominos.erase (m + 1) := fun h ↦ hm2 (Finset.mem_of_mem_erase h)
          have hd := congrArg LineTiling.dominos heq
          dsimp only at hd
          rw [Finset.erase_eq_of_notMem hm1', Finset.erase_eq_of_notMem hm2'] at hd
          ext d
          by_cases hdm : d = m + 1
          · subst hdm; exact iff_of_true h1 h2
          · have hmem := Finset.ext_iff.mp hd d
            simpa [Finset.mem_erase, hdm] using hmem
        · intro T' _
          have hm1_not : m + 1 ∉ T'.dominos := fun h ↦ by have := (T'.mem_Ico (m + 1) h).2; omega
          have hm_not : m ∉ T'.dominos := fun h ↦ by have := (T'.mem_Ico m h).2; omega
          let T : LineTiling (m + 2) :=
            ⟨insert (m + 1) T'.dominos,
              fun d hd ↦ by
                rcases Finset.mem_insert.mp hd with rfl | hd'
                · omega
                · have := T'.mem_Ico d hd'; omega,
              fun d hd hpred ↦ by
                rcases Finset.mem_insert.mp hd with rfl | hd'
                · rcases Finset.mem_insert.mp hpred with h0 | hm'
                  · omega
                  · exact hm_not (by simpa using hm')
                · rcases Finset.mem_insert.mp hpred with h0 | hpred'
                  · have := (T'.mem_Ico d hd').2; omega
                  · exact T'.disjoint_pred d hd' hpred'⟩
          refine ⟨T, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_insert_self _ _⟩), ?_⟩
          ext d
          simp only [T, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨_, hne, rfl | hd'⟩
            · exact absurd rfl hne
            · exact hd'
          · intro hd'
            have := (T'.mem_Ico d hd').2
            exact ⟨by omega, by omega, Or.inr hd'⟩
        · intro T hT
          have hm1 : m + 1 ∈ T.dominos := (Finset.mem_filter.mp hT).2
          have hm0 : m ∉ T.dominos := T.disjoint_pred (m + 1) hm1
          set T' : LineTiling m :=
            ⟨(T.dominos.erase (m + 1)).erase m,
              fun d hd ↦ by
                rw [Finset.mem_erase, Finset.mem_erase] at hd
                have hI := T.mem_Ico d hd.2.2
                omega,
              fun d hd hpred ↦ by
                rw [Finset.mem_erase, Finset.mem_erase] at hd hpred
                exact T.disjoint_pred d hd.2.2 hpred.2.2⟩
          have hdom_erase : T'.dominos = T.dominos.erase (m + 1) :=
            Finset.erase_eq_of_notMem (by simp [hm0])
          have hdom_ins : T.dominos = insert (m + 1) T'.dominos := by
            rw [hdom_erase, Finset.insert_erase hm1]
          have hm1_not : m + 1 ∉ T'.dominos := by rw [hdom_erase]; exact Finset.notMem_erase _ _
          have hsq : T.squares = T'.squares := by
            ext p
            simp only [LineTiling.mem_squares_iff, hdom_ins, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨hp, ⟨hne1, hp1⟩, ⟨hne2, hp2⟩⟩
              exact ⟨by omega, hp1, hp2⟩
            · rintro ⟨hp, hp1, hp2⟩
              exact ⟨by omega, ⟨by omega, hp1⟩, ⟨by omega, hp2⟩⟩
          rw [lineTilingWeight_eq, lineTilingWeight_eq, hsq, hdom_ins,
            Finset.prod_insert hm1_not]
          ring
      rw [hsplit, hbr1, hbr2, lineDominoWeight_eq]
      simp only [Nat.add_sub_cancel]
      ring

/-! ### Lemma 6 (`lem:combi_Nx`): Modified Tilings on the $L$-Star -/

/-- Lemma 6 (`lem:combi_Nx`) of `arXiv:2403.02057`: for $L = 2l + 1$, $N_L^\gamma(x)$ equals the
sum of the weights of all modified tilings on the $L$-star (tilings with no domino covering
$\langle 0, L - 1 \rangle$ and square weight $x$ at $\langle 0 \rangle$). -/
theorem num_eval_eq_sum_modifiedStarTilingWeight (l : ℕ) (γ : ℝ) (x : ℂ) :
    (quasiChebyshevNum l γ (2 * l + 1)).eval x =
      ∑ T ∈ Finset.univ.filter (fun T : StarTiling (2 * l + 1) ↦ T.IsModified),
        modifiedStarTilingWeight l γ x T := by
  rw [num_eval_eq_sum_lineTilingWeight]
  let L := 2 * l + 1
  have hcast_inj : Set.InjOn (fun d : ℕ ↦ (d : ZMod L)) {d | d < L} := by
    intro a ha b hb hab
    have h1 := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    exact h1
  -- Bijection from LineTiling L to modified StarTiling L via Nat.cast.
  refine Finset.sum_nbij (fun T : LineTiling L ↦
      ⟨T.dominos.image (fun d : ℕ ↦ (d : ZMod L)), ?_⟩) ?_ ?_ ?_ ?_
  · intro d hd hpred
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hpred with ⟨b, hb, hba⟩
    have haI := T.mem_Ico a ha
    have hbI := T.mem_Ico b hb
    have ha1_cast : ((a - 1 : ℕ) : ZMod L) = (a : ZMod L) - 1 := by
      rw [Nat.cast_sub haI.1, Nat.cast_one]
    have hba' : (b : ZMod L) = ((a - 1 : ℕ) : ZMod L) := hba.trans ha1_cast.symm
    have ha1_lt : a - 1 < L := Nat.lt_of_le_of_lt (Nat.sub_le a 1) haI.2
    have hEq : b = a - 1 := hcast_inj hbI.2 ha1_lt hba'
    exact T.disjoint_pred a ha (hEq ▸ hb)
  · intro T _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [StarTiling.isModified_iff]
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨a, ha, ha0⟩
    have haI := T.mem_Ico a ha
    have := congrArg ZMod.val ha0
    rw [ZMod.val_natCast_of_lt haI.2, ZMod.val_zero] at this
    omega
  · intro T₁ _ T₂ _ heq
    have hd := congrArg StarTiling.dominos heq
    dsimp only at hd
    ext a
    constructor
    · intro ha
      have haI := T₁.mem_Ico a ha
      have hmem : (a : ZMod L) ∈ T₂.dominos.image (fun d : ℕ ↦ (d : ZMod L)) := by
        rw [← hd]; exact Finset.mem_image_of_mem _ ha
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hba⟩
      have hbI := T₂.mem_Ico b hb
      have hEq : b = a := hcast_inj hbI.2 haI.2 hba
      rwa [← hEq]
    · intro ha
      have haI := T₂.mem_Ico a ha
      have hmem : (a : ZMod L) ∈ T₁.dominos.image (fun d : ℕ ↦ (d : ZMod L)) := by
        rw [hd]; exact Finset.mem_image_of_mem _ ha
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hba⟩
      have hbI := T₁.mem_Ico b hb
      have hEq : b = a := hcast_inj hbI.2 haI.2 hba
      rwa [← hEq]
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_filter] at hS
    have h0S : (0 : ZMod L) ∉ S.dominos := (StarTiling.isModified_iff S).mp hS.2
    let T : LineTiling L :=
      ⟨S.dominos.image ZMod.val,
        fun d hd ↦ by
          rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
          refine ⟨?_, a.val_lt⟩
          by_contra hlt
          have hval0 : a.val = 0 := by omega
          have ha0 : a = 0 := (ZMod.val_eq_zero a).mp hval0
          exact h0S (ha0 ▸ ha),
        fun d hd hpred ↦ by
          rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hpred with ⟨b, hb, hba⟩
          have ha_pos : 1 ≤ a.val := by
            by_contra hlt
            exact h0S ((ZMod.val_eq_zero a).mp (by omega) ▸ ha)
          have hEq : b = a - 1 := by
            rw [← ZMod.natCast_zmod_val b, hba, Nat.cast_sub ha_pos, ZMod.natCast_zmod_val,
              Nat.cast_one]
          exact S.disjoint_pred a ha (hEq ▸ hb)⟩
    refine ⟨T, Finset.mem_univ _, ?_⟩
    ext a
    simp only [T, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      simpa using hb
    · intro ha
      exact ⟨a.val, ⟨a, ha, rfl⟩, ZMod.natCast_zmod_val a⟩
  · intro T _
    set S : StarTiling L :=
      ⟨T.dominos.image (fun d : ℕ ↦ (d : ZMod L)), fun d hd hpred ↦ by
        rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hpred with ⟨b, hb, hba⟩
        have haI := T.mem_Ico a ha
        have hbI := T.mem_Ico b hb
        have ha1_cast : ((a - 1 : ℕ) : ZMod L) = (a : ZMod L) - 1 := by
          rw [Nat.cast_sub haI.1, Nat.cast_one]
        have ha1_lt : a - 1 < L := Nat.lt_of_le_of_lt (Nat.sub_le a 1) haI.2
        have hEq : b = a - 1 := hcast_inj hbI.2 ha1_lt (hba.trans ha1_cast.symm)
        exact T.disjoint_pred a ha (hEq ▸ hb)⟩
    rw [lineTilingWeight_eq, modifiedStarTilingWeight_eq]
    congr 1
    · -- Match square products via p ↦ (p : ZMod L).
      refine Finset.prod_nbij (fun p : ℕ ↦ (p : ZMod L)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [LineTiling.mem_squares_iff] at hp
        rw [StarTiling.mem_squares_iff]
        constructor
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨d, hd, hdp⟩
          have hEq : d = p := hcast_inj (T.mem_Ico d hd).2 hp.1 hdp
          exact hp.2.1 (hEq ▸ hd)
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨d, hd, hdp⟩
          have hdI := T.mem_Ico d hd
          by_cases hpL : p + 1 < L
          · have hdp' : (d : ZMod L) = ((p + 1 : ℕ) : ZMod L) := by
              simpa [Nat.cast_add, Nat.cast_one] using hdp
            have hEq : d = p + 1 := hcast_inj hdI.2 hpL hdp'
            exact hp.2.2 (hEq ▸ hd)
          · have hp_eq : p + 1 = L := by omega
            have hdp0 : (d : ZMod L) = 0 := by
              calc (d : ZMod L) = (p : ZMod L) + 1 := hdp
                _ = ((p + 1 : ℕ) : ZMod L) := by simp
                _ = (L : ZMod L) := by rw [hp_eq]
                _ = 0 := ZMod.natCast_self L
            have hval := congrArg ZMod.val hdp0
            rw [ZMod.val_natCast_of_lt hdI.2, ZMod.val_zero] at hval
            omega
      · intro p₁ hp₁ p₂ hp₂ heq
        exact hcast_inj ((LineTiling.mem_squares_iff T p₁).mp hp₁).1
          ((LineTiling.mem_squares_iff T p₂).mp hp₂).1 heq
      · intro q hq
        rw [Finset.mem_coe, StarTiling.mem_squares_iff] at hq
        refine ⟨q.val, Finset.mem_coe.mpr ((LineTiling.mem_squares_iff T q.val).mpr
          ⟨q.val_lt, ?_, ?_⟩), ZMod.natCast_zmod_val q⟩
        · intro hmem
          exact hq.1 (Finset.mem_image.mpr ⟨q.val, hmem, ZMod.natCast_zmod_val q⟩)
        · intro hmem
          have hq1 : ((q.val + 1 : ℕ) : ZMod L) = q + 1 := by simp
          exact hq.2 (Finset.mem_image.mpr ⟨q.val + 1, hmem, hq1⟩)
      · intro p hp
        have hpL : p < L := ((LineTiling.mem_squares_iff T p).mp hp).1
        have hzero : (p : ZMod L) = 0 ↔ p = 0 := by
          constructor
          · intro h
            have := congrArg ZMod.val h
            rwa [ZMod.val_natCast_of_lt hpL, ZMod.val_zero] at this
          · rintro rfl; simp
        simp [hzero]
    · -- Match domino products via d ↦ (d : ZMod L).
      refine Finset.prod_nbij (fun d : ℕ ↦ (d : ZMod L)) ?_ ?_ ?_ ?_
      · intro d hd; exact Finset.mem_image_of_mem _ hd
      · intro d₁ hd₁ d₂ hd₂ heq
        exact hcast_inj (T.mem_Ico d₁ hd₁).2 (T.mem_Ico d₂ hd₂).2 heq
      · intro q hq
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨d, hd, rfl⟩
        exact ⟨d, Finset.mem_coe.mpr hd, rfl⟩
      · intro d hd
        have hd1 : 1 ≤ d := (T.mem_Ico d hd).1
        rw [lineDominoWeight_eq, starDominoWeight_eq]
        have hsub : (d : ZMod L) - 1 = ((d - 1 : ℕ) : ZMod L) := by
          rw [Nat.cast_sub hd1, Nat.cast_one]
        rw [hsub, scaledTanZMod_natCast, scaledTanZMod_natCast]

/-! ### Lemma 5 (`lem:combi_2Nx`): Full $L$-Star Tiling Interpretation of $2 N_L^\gamma(x)$ -/

/-- Lemma 5 (`lem:combi_2Nx`) of `arXiv:2403.02057`: for $L = 2l + 1$, $2 N_L^\gamma(x)$ equals
the sum of the weights of all tilings on the $L$-star. -/
theorem two_mul_num_eval_eq_sum_starTilingWeight (l : ℕ) (γ : ℝ) (x : ℂ) :
    2 * (quasiChebyshevNum l γ (2 * l + 1)).eval x =
      ∑ T : StarTiling (2 * l + 1), starTilingWeight l γ x T := by
  rw [num_eval_eq_sum_modifiedStarTilingWeight]
  let L := 2 * l + 1
  -- Partition StarTiling L into A (0∉D, 1∉D), B (0∉D, 1∈D), and C3 (0∈D).
  let A : Finset (StarTiling L) :=
    Finset.univ.filter fun T ↦ (0 : ZMod L) ∉ T.dominos ∧ (1 : ZMod L) ∉ T.dominos
  let B : Finset (StarTiling L) :=
    Finset.univ.filter fun T ↦ (0 : ZMod L) ∉ T.dominos ∧ (1 : ZMod L) ∈ T.dominos
  let C3 : Finset (StarTiling L) :=
    Finset.univ.filter fun T ↦ (0 : ZMod L) ∈ T.dominos
  let ModSet : Finset (StarTiling L) :=
    Finset.univ.filter fun T ↦ T.IsModified
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro T hA hB
    exact (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hB).2.2
  have hAB_union : A ∪ B = ModSet := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      StarTiling.isModified_iff, A, B, ModSet]
    tauto
  have hModC3_disj : Disjoint ModSet C3 := by
    rw [Finset.disjoint_left]
    intro T hM hC
    exact (StarTiling.isModified_iff T).mp (Finset.mem_filter.mp hM).2 (Finset.mem_filter.mp hC).2
  have hAll_union : ModSet ∪ C3 = Finset.univ := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      StarTiling.isModified_iff, ModSet, C3]
    tauto
  -- On A, 0 is a square, so starTilingWeight = 2 * modifiedStarTilingWeight.
  have hA_eq : ∑ T ∈ A, starTilingWeight l γ x T =
      2 * ∑ T ∈ A, modifiedStarTilingWeight l γ x T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hA' := (Finset.mem_filter.mp hT).2
    have h0sq : (0 : ZMod L) ∈ T.squares :=
      (StarTiling.mem_squares_iff T 0).mpr ⟨hA'.1, by simpa using hA'.2⟩
    rw [starTilingWeight_eq, modifiedStarTilingWeight_eq]
    have hprod : ∏ p ∈ T.squares, (if p = 0 then x else 2 * x) =
        x * (2 * x) ^ (T.squares.card - 1) := by
      rw [← Finset.mul_prod_erase T.squares _ h0sq]
      simp only [↓reduceIte]
      congr 1
      have hconst : ∏ p ∈ T.squares.erase 0, (if p = 0 then x else 2 * x) =
          ∏ _p ∈ T.squares.erase 0, (2 * x) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        simp [(Finset.mem_erase.mp hp).1]
      rw [hconst, Finset.prod_const, Finset.card_erase_of_mem h0sq]
    have hpos : 1 ≤ T.squares.card := Finset.card_pos.mpr ⟨0, h0sq⟩
    rw [hprod]
    have hpow : (2 * x) ^ T.squares.card = (2 * x) * (2 * x) ^ (T.squares.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    rw [hpow]
    ring
  -- On B, 0 is not a square (covered by domino ⟨1, 0⟩), so starTilingWeight = modified.
  have hB_eq : ∑ T ∈ B, starTilingWeight l γ x T =
      ∑ T ∈ B, modifiedStarTilingWeight l γ x T := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hB' := (Finset.mem_filter.mp hT).2
    have h0nsq : (0 : ZMod L) ∉ T.squares := by
      rw [StarTiling.mem_squares_iff]; simp [hB'.2]
    rw [starTilingWeight_eq, modifiedStarTilingWeight_eq]
    congr 1
    have hconst : ∏ p ∈ T.squares, (if p = 0 then x else 2 * x) =
        ∏ _p ∈ T.squares, (2 * x) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp0 : p ≠ 0 := fun h ↦ h0nsq (h ▸ hp)
      simp [hp0]
    rw [hconst, Finset.prod_const]
  -- Reflection bijects C3 onto B preserving starTilingWeight.
  have hC3_eq : ∑ T ∈ C3, starTilingWeight l γ x T =
      ∑ T ∈ B, starTilingWeight l γ x T := by
    refine Finset.sum_nbij StarTiling.reflect ?_ ?_ ?_ ?_
    · intro T hT
      have h0 : (0 : ZMod L) ∈ T.dominos := (Finset.mem_filter.mp hT).2
      have h1_not : (1 : ZMod L) ∉ T.dominos := fun h1 ↦
        T.disjoint_pred 1 h1 (by simpa using h0)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro h0r
        rw [StarTiling.reflect_dominos, Finset.mem_image] at h0r
        rcases h0r with ⟨a, ha, ha0⟩
        have ha1 : a = 1 := sub_eq_zero.mp ha0 |>.symm
        exact h1_not (ha1 ▸ ha)
      · rw [StarTiling.reflect_dominos, Finset.mem_image]
        exact ⟨0, h0, by ring⟩
    · intro T₁ _ T₂ _ heq
      have := congrArg StarTiling.reflect heq
      simpa using this
    · intro S hS
      have hS' := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
      refine ⟨S.reflect, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
        StarTiling.reflect_reflect S⟩
      rw [StarTiling.reflect_dominos, Finset.mem_image]
      exact ⟨1, hS'.2, by ring⟩
    · intro T _
      exact (starTilingWeight_reflect l γ x T).symm
  -- Combine the three pieces.
  calc 2 * ∑ T ∈ ModSet, modifiedStarTilingWeight l γ x T
      = 2 * ((∑ T ∈ A, modifiedStarTilingWeight l γ x T) +
          (∑ T ∈ B, modifiedStarTilingWeight l γ x T)) := by
        rw [← hAB_union, Finset.sum_union hAB_disj]
    _ = (∑ T ∈ A, starTilingWeight l γ x T) +
          (∑ T ∈ B, starTilingWeight l γ x T) +
          (∑ T ∈ C3, starTilingWeight l γ x T) := by
        rw [hA_eq, hB_eq, hC3_eq, hB_eq]
        ring
    _ = (∑ T ∈ ModSet, starTilingWeight l γ x T) +
          (∑ T ∈ C3, starTilingWeight l γ x T) := by
        rw [← hAB_union, Finset.sum_union hAB_disj]
    _ = ∑ T : StarTiling L, starTilingWeight l γ x T := by
        rw [← Finset.sum_union hModC3_disj, hAll_union]

/-! ### Lemma 7 (`lem:combi_Tgamma`): $L$-Star Tiling Interpretation of $2\gamma^L T_L(x/\gamma)$ -/

/-- At $\gamma = 1$, `quasiChebyshevNum l 1 n` is the Chebyshev polynomial of the first kind
$T_n(X)$. -/
theorem quasiChebyshevNum_one_eq_chebyshevT (l n : ℕ) :
    quasiChebyshevNum l 1 n = Polynomial.Chebyshev.T ℂ (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [quasiChebyshevNum_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
      simp only [scaledTan_one, Complex.ofReal_zero, mul_zero, sub_zero, add_zero, mul_one,
        map_one, one_mul]
      have hT := Polynomial.Chebyshev.T_add_two ℂ (m : ℤ)
      have h1 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
      have h2 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2] at hT
      rw [hT]
      simp [map_ofNat]

/-- Lemma 7 (`lem:combi_Tgamma`) of `arXiv:2403.02057`: for $L = 2l + 1$ and $\gamma \ne 0$,
$2\gamma^L T_L(x/\gamma)$ equals the sum of weights of all tilings on the $L$-star where each
square has weight $2x$ and each domino has weight $-\gamma^2$. -/
theorem two_mul_pow_chebyshevT_eq_sum_starTilingWeight (l : ℕ) {γ : ℂ} (hγ : γ ≠ 0) (x : ℂ) :
    2 * γ ^ (2 * l + 1) * (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (x / γ) =
      ∑ T : StarTiling (2 * l + 1), chebyshevStarTilingWeight γ x T := by
  have hL4 := two_mul_num_eval_eq_sum_starTilingWeight l 1 (x / γ)
  rw [quasiChebyshevNum_one_eq_chebyshevT] at hL4
  have hcast : ((2 * l + 1 : ℕ) : ℤ) = (2 * l + 1 : ℤ) := by push_cast; ring
  rw [hcast] at hL4
  calc 2 * γ ^ (2 * l + 1) * (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (x / γ)
      = γ ^ (2 * l + 1) *
          (2 * (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (x / γ)) := by ring
    _ = γ ^ (2 * l + 1) * ∑ T : StarTiling (2 * l + 1), starTilingWeight l 1 (x / γ) T := by
        rw [hL4]
    _ = ∑ T : StarTiling (2 * l + 1), chebyshevStarTilingWeight γ x T := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [starTilingWeight_eq, chebyshevStarTilingWeight_eq]
        have hdw : ∀ d : ZMod (2 * l + 1), starDominoWeight l 1 d = -1 := by
          intro d; rw [starDominoWeight_eq]; simp
        simp only [hdw, Finset.prod_const]
        have hcard : T.squares.card + 2 * T.dominos.card = 2 * l + 1 :=
          T.card_squares_add_two_mul_card_dominos
        have hpow : γ ^ (2 * l + 1) = γ ^ T.squares.card * (γ ^ 2) ^ T.dominos.card := by
          rw [← pow_mul, ← pow_add, hcard]
        rw [hpow]
        calc γ ^ T.squares.card * (γ ^ 2) ^ T.dominos.card *
              ((2 * (x / γ)) ^ T.squares.card * (-1) ^ T.dominos.card)
            = (γ * (2 * (x / γ))) ^ T.squares.card * (γ ^ 2 * (-1)) ^ T.dominos.card := by
              rw [mul_pow, mul_pow]; ring
          _ = (2 * x) ^ T.squares.card * (-γ ^ 2) ^ T.dominos.card := by
              congr 1
              · congr 1; field_simp [hγ]
              · congr 1; ring

/-! ### Lemma 8 (`lem:compare_w`): Weight Equivalence Between Type A and Type B Tilings -/

/-- Auxiliary identity for a single tiling $T$: averaging `typeAWeight` over all $L$ cyclic
rotations $T(j)$ yields $L \cdot \mathrm{typeBWeight}(T)$. -/
private theorem sum_rotate_typeAWeight {L : ℕ} [NeZero L] (hL : Odd L) (w : ℂ)
    (T : StarTiling L) :
    ∑ j : ZMod L, typeAWeight L w (T.rotate j) = (L : ℂ) * typeBWeight L w T := by
  let lowers : Finset (ZMod L) := T.dominos.image (· - 1)
  let U : Finset (ZMod L) := T.dominos ∪ lowers
  let ε : ZMod L → ℂ := fun p ↦ if p ∈ T.dominos then -1 else 1
  have hdisj : Disjoint T.dominos lowers := by
    rw [Finset.disjoint_left]
    intro p hp hpl
    rcases Finset.mem_image.mp hpl with ⟨d, hd, rfl⟩
    exact T.disjoint_pred d hd hp
  have hinj_pred : Function.Injective (fun d : ZMod L ↦ d - 1) :=
    fun _ _ h ↦ sub_left_inj.mp h
  -- Express typeAWeight (T.rotate j) as ∏ p ∈ U, (1 + ε p * (I * t(p + j) * w)).
  have hA_prod : ∀ j : ZMod L,
      typeAWeight L w (T.rotate j) =
        ∏ p ∈ U, (1 + ε p * (Complex.I * (tanTerm L (p + j) : ℂ) * w)) := by
    intro j
    rw [typeAWeight_eq, StarTiling.rotate_dominos,
      Finset.prod_image (fun _ _ _ _ h ↦ add_right_cancel h), Finset.prod_mul_distrib]
    rw [Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun d hd ↦ ?_
      simp only [ε, hd, ↓reduceIte]
      ring
    · rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj_pred h)]
      refine Finset.prod_congr rfl fun d hd ↦ ?_
      have hnot : d - 1 ∉ T.dominos := T.disjoint_pred d hd
      have hsub : d + j - 1 = d - 1 + j := by ring
      simp only [ε, hnot, ↓reduceIte, hsub]
      ring
  -- Express typeBWeight T as ∏ p ∈ U, (1 + ε p * w).
  have hB_prod : ∀ u : ℂ,
      typeBWeight L u T = ∏ p ∈ U, (1 + ε p * u) := by
    intro u
    rw [typeBWeight_eq, Finset.prod_mul_distrib, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun d hd ↦ ?_
      simp only [ε, hd, ↓reduceIte]
      ring
    · rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj_pred h)]
      refine Finset.prod_congr rfl fun d hd ↦ ?_
      have hnot : d - 1 ∉ T.dominos := T.disjoint_pred d hd
      simp only [ε, hnot, ↓reduceIte]
      ring
  -- Expand LHS using Finset.prod_one_add, swap sums, and apply Lemma 9.
  have hLHS : ∑ j : ZMod L, typeAWeight L w (T.rotate j) =
      ∑ S ∈ U.powerset,
        (w ^ S.card * ∏ p ∈ S, ε p) * (if Even S.card then (L : ℂ) else 0) := by
    calc ∑ j : ZMod L, typeAWeight L w (T.rotate j)
        = ∑ j : ZMod L, ∑ S ∈ U.powerset,
            ∏ p ∈ S, (ε p * (Complex.I * (tanTerm L (p + j) : ℂ) * w)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hA_prod j, Finset.prod_one_add]
      _ = ∑ S ∈ U.powerset, ∑ j : ZMod L,
            ∏ p ∈ S, (ε p * (Complex.I * (tanTerm L (p + j) : ℂ) * w)) :=
          Finset.sum_comm
      _ = ∑ S ∈ U.powerset,
            (w ^ S.card * ∏ p ∈ S, ε p) * (if Even S.card then (L : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← sum_prod_I_mul_tan_eq hL S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
          ring
  -- Expand RHS using evenness of typeBWeight in w.
  have hB_even : typeBWeight L (-w) T = typeBWeight L w T := by
    rw [typeBWeight_eq, typeBWeight_eq]
    refine Finset.prod_congr rfl fun _ _ ↦ by ring
  have h2B : 2 * typeBWeight L w T =
      ∑ S ∈ U.powerset, (w ^ S.card * ∏ p ∈ S, ε p) * (if Even S.card then (2 : ℂ) else 0) := by
    calc 2 * typeBWeight L w T
        = typeBWeight L w T + typeBWeight L (-w) T := by rw [hB_even]; ring
      _ = (∑ S ∈ U.powerset, ∏ p ∈ S, (ε p * w)) +
            (∑ S ∈ U.powerset, ∏ p ∈ S, (ε p * (-w))) := by
          rw [hB_prod w, hB_prod (-w), Finset.prod_one_add, Finset.prod_one_add]
      _ = ∑ S ∈ U.powerset, ((∏ p ∈ S, (ε p * w)) + (∏ p ∈ S, (ε p * (-w)))) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ S ∈ U.powerset,
            (w ^ S.card * ∏ p ∈ S, ε p) * (if Even S.card then (2 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, neg_eq_neg_one_mul, mul_pow]
          by_cases he : Even S.card
          · simp only [he, ↓reduceIte, he.neg_one_pow]
            ring
          · simp only [he, ↓reduceIte]
            have ho : Odd S.card := Nat.not_even_iff_odd.mp he
            rw [ho.neg_one_pow]
            ring
  have hRHS : (L : ℂ) * typeBWeight L w T =
      ∑ S ∈ U.powerset,
        (w ^ S.card * ∏ p ∈ S, ε p) * (if Even S.card then (L : ℂ) else 0) := by
    have h2 : (2 : ℂ) * ((L : ℂ) * typeBWeight L w T) =
        (2 : ℂ) * ∑ S ∈ U.powerset,
          (w ^ S.card * ∏ p ∈ S, ε p) * (if Even S.card then (L : ℂ) else 0) := by
      calc (2 : ℂ) * ((L : ℂ) * typeBWeight L w T)
          = (L : ℂ) * (2 * typeBWeight L w T) := by ring
        _ = (L : ℂ) * ∑ S ∈ U.powerset,
              (w ^ S.card * ∏ p ∈ S, ε p) * (if Even S.card then (2 : ℂ) else 0) := by rw [h2B]
        _ = (2 : ℂ) * ∑ S ∈ U.powerset,
              (w ^ S.card * ∏ p ∈ S, ε p) * (if Even S.card then (L : ℂ) else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            split_ifs <;> ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  rw [hLHS, hRHS]

/-- Lemma 8 (`lem:compare_w`) of `arXiv:2403.02057`: for odd $L$, any fixed domino count
$n_d \in \mathbb{N}$, and any $w \in \mathbb{C}$, the sum of type A weights over all $L$-star
tilings with $n_d$ dominos equals the sum of type B weights over the same tilings. -/
theorem sum_typeAWeight_eq_sum_typeBWeight {L : ℕ} [NeZero L] (hL : Odd L) (nd : ℕ) (w : ℂ) :
    ∑ T ∈ Finset.univ.filter (fun T : StarTiling L ↦ T.dominos.card = nd), typeAWeight L w T =
      ∑ T ∈ Finset.univ.filter (fun T : StarTiling L ↦ T.dominos.card = nd), typeBWeight L w T := by
  let Snd : Finset (StarTiling L) :=
    Finset.univ.filter fun T : StarTiling L ↦ T.dominos.card = nd
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hrot_sum : ∀ j : ZMod L,
      ∑ T ∈ Snd, typeAWeight L w (T.rotate j) = ∑ T ∈ Snd, typeAWeight L w T := by
    intro j
    refine Finset.sum_nbij (StarTiling.rotate j) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter] at hT ⊢
      exact ⟨Finset.mem_univ _, by rw [StarTiling.card_rotate_dominos, hT.2]⟩
    · intro T₁ _ T₂ _ heq
      have h := congrArg (StarTiling.rotate (-j)) heq
      simpa [StarTiling.rotate_rotate] using h
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter] at hT
      refine ⟨T.rotate (-j), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [StarTiling.card_rotate_dominos, hT.2]⟩), ?_⟩
      simp [StarTiling.rotate_rotate]
    · intro _ _; rfl
  have hmul : (L : ℂ) * ∑ T ∈ Snd, typeAWeight L w T =
      (L : ℂ) * ∑ T ∈ Snd, typeBWeight L w T := by
    calc (L : ℂ) * ∑ T ∈ Snd, typeAWeight L w T
        = ∑ _j : ZMod L, ∑ T ∈ Snd, typeAWeight L w T := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ j : ZMod L, ∑ T ∈ Snd, typeAWeight L w (T.rotate j) := by
          refine Finset.sum_congr rfl fun j _ ↦ (hrot_sum j).symm
      _ = ∑ T ∈ Snd, ∑ j : ZMod L, typeAWeight L w (T.rotate j) := Finset.sum_comm
      _ = ∑ T ∈ Snd, (L : ℂ) * typeBWeight L w T := by
          refine Finset.sum_congr rfl fun T _ ↦ sum_rotate_typeAWeight hL w T
      _ = (L : ℂ) * ∑ T ∈ Snd, typeBWeight L w T := (Finset.mul_sum _ _ _).symm
  exact mul_left_cancel₀ hLne hmul

/-! ### Eq. (41) (`eq:final_N`): Explicit Formula for $N_L^\gamma(x)$ -/

/-- Eq. (41) (`eq:final_N`) of `arXiv:2403.02057`: for $L = 2l + 1$, $\gamma \in (0, 1]$, and
$x \in \mathbb{C}$, $N_L^\gamma(x) = \gamma^L T_L(x / \gamma)$. -/
theorem quasiChebyshevNum_eval_eq_pow_mul_chebyshevT (l : ℕ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x : ℂ) :
    (quasiChebyshevNum l γ (2 * l + 1)).eval x =
      (γ : ℂ) ^ (2 * l + 1) * (Polynomial.Chebyshev.T ℂ (2 * l + 1 : ℤ)).eval (x / (γ : ℂ)) := by
  have hγne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ0.ne'
  let L := 2 * l + 1
  have hLodd : Odd L := ⟨l, rfl⟩
  let w : ℂ := (Real.sqrt (1 - γ ^ 2) : ℂ)
  have hw_sq : 1 - w ^ 2 = (γ : ℂ) ^ 2 := by
    have hnn : 0 ≤ 1 - γ ^ 2 := by nlinarith
    have hreal : Real.sqrt (1 - γ ^ 2) ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt hnn
    have hC : w ^ 2 = 1 - (γ : ℂ) ^ 2 := by
      simp only [w]
      exact_mod_cast hreal
    rw [hC]; ring
  have h2eq : 2 * (quasiChebyshevNum l γ L).eval x =
      2 * (γ : ℂ) ^ L * (Polynomial.Chebyshev.T ℂ (L : ℤ)).eval (x / (γ : ℂ)) := by
    have hLcast : (L : ℤ) = (2 * l + 1 : ℤ) := by simp [L]
    rw [two_mul_num_eval_eq_sum_starTilingWeight, hLcast,
      two_mul_pow_chebyshevT_eq_sum_starTilingWeight l hγne x]
    -- Group both sums over StarTiling L by domino count nd ∈ range (L + 1).
    have hmap : ∀ T ∈ (Finset.univ : Finset (StarTiling L)),
        T.dominos.card ∈ Finset.range (L + 1) := by
      intro T _
      rw [Finset.mem_range]
      have := T.card_squares_add_two_mul_card_dominos
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap (f := starTilingWeight l γ x),
      ← Finset.sum_fiberwise_of_maps_to hmap (f := chebyshevStarTilingWeight (γ : ℂ) x)]
    refine Finset.sum_congr rfl fun nd _ ↦ ?_
    have hA_eq :
        ∑ T ∈ Finset.univ.filter (fun T : StarTiling L ↦ T.dominos.card = nd),
          starTilingWeight l γ x T =
        (2 * x) ^ (L - 2 * nd) * (-1 : ℂ) ^ nd *
          ∑ T ∈ Finset.univ.filter (fun T : StarTiling L ↦ T.dominos.card = nd),
            typeAWeight L w T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hnd : T.dominos.card = nd := (Finset.mem_filter.mp hT).2
      have hsq : T.squares.card = L - 2 * nd := by
        have := T.card_squares_add_two_mul_card_dominos; omega
      rw [starTilingWeight_eq, typeAWeight_eq, hsq]
      have hprod : ∏ d ∈ T.dominos, starDominoWeight l γ d =
          (-1 : ℂ) ^ nd * ∏ d ∈ T.dominos,
            (1 - Complex.I * (tanTerm L d : ℂ) * w) *
              (1 + Complex.I * (tanTerm L (d - 1) : ℂ) * w) := by
        rw [← hnd, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun d _ ↦ ?_
        rw [starDominoWeight_eq, scaledTanZMod_eq, scaledTanZMod_eq]
        simp only [w, Complex.ofReal_mul]
        ring
      rw [hprod]
      ring
    have hB_eq :
        ∑ T ∈ Finset.univ.filter (fun T : StarTiling L ↦ T.dominos.card = nd),
          chebyshevStarTilingWeight (γ : ℂ) x T =
        (2 * x) ^ (L - 2 * nd) * (-1 : ℂ) ^ nd *
          ∑ T ∈ Finset.univ.filter (fun T : StarTiling L ↦ T.dominos.card = nd),
            typeBWeight L w T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hnd : T.dominos.card = nd := (Finset.mem_filter.mp hT).2
      have hsq : T.squares.card = L - 2 * nd := by
        have := T.card_squares_add_two_mul_card_dominos; omega
      rw [chebyshevStarTilingWeight_eq, typeBWeight_eq, hsq, hnd, Finset.prod_const, hnd]
      have hfac : (1 - w) * (1 + w) = (γ : ℂ) ^ 2 := by
        calc (1 - w) * (1 + w) = 1 - w ^ 2 := by ring
          _ = (γ : ℂ) ^ 2 := hw_sq
      rw [hfac]
      calc (2 * x) ^ (L - 2 * nd) * (-(γ : ℂ) ^ 2) ^ nd
          = (2 * x) ^ (L - 2 * nd) * ((-1 : ℂ) * (γ : ℂ) ^ 2) ^ nd := by ring
        _ = (2 * x) ^ (L - 2 * nd) * (-1 : ℂ) ^ nd * ((γ : ℂ) ^ 2) ^ nd := by
            rw [mul_pow]; ring
    rw [hA_eq, hB_eq, sum_typeAWeight_eq_sum_typeBWeight hLodd nd w]
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2eq' : 2 * (quasiChebyshevNum l γ L).eval x =
      2 * ((γ : ℂ) ^ L * (Polynomial.Chebyshev.T ℂ (L : ℤ)).eval (x / (γ : ℂ))) := by
    simpa [mul_assoc] using h2eq
  exact mul_left_cancel₀ h2ne h2eq'

end Papers.arxiv_2403_02057
