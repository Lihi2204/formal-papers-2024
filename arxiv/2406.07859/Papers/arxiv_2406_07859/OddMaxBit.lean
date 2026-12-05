module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07859.Basic

/-!
# Characterization of Boolean Functions with `mbs(f) ≤ 1`

This module formalizes Appendix B.1 of Byramji, Jha, Kayal, and Mittal (`arXiv:2406.07859`):
`ODD-MAX-BIT` on monomials, its multilinear polynomial expansion, Claim `mbs(f)=1`, the
characterization of all Boolean functions with `mbs(f) ≤ 1` as `ODD-MAX-BIT` (or its negation),
and the consequence `MCC(f) = mbs(f)` whenever `mbs(f) ≤ 1`.

## Main definitions

* `oddMaxBit`: `ODD-MAX-BIT` evaluated on a list of monomials.

## Main results

* `bitVal_oddMaxBit`: polynomial expansion
  `OMB(X_{S₁}, ..., X_{S_k})(x) = ∑_{j=0}^{k-1} (-1)^j ∏_{r ≤ j} X_{S_r}(x)`.
* `exists_min_true_of_monotoneBlockSensitivity_eq_one` (Claim `mbs(f)=1`):
  if `mbs(f) = 1` and `f(0^n) = 0`, there is `x` with `f(x) = 1` and `f(y) = 0` for all `y ≱ x`.
* `exists_oddMaxBit_of_monotoneBlockSensitivity_le_one` (Lemma, Appendix B.1):
  if `mbs(f) ≤ 1`, then `f = oddMaxBit L` or `f = !oddMaxBit L` for a nonempty list `L`.
* `monotoneCertificate_eq_monotoneBlockSensitivity_of_le_one`:
  if `mbs(f) ≤ 1`, then `MCC(f) = mbs(f)` (and hence `fmbs(f) = mbs(f)`).
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

/-- `ODD-MAX-BIT` on a list of monomials `[S₁, ..., S_k]`, defined recursively so that
`oddMaxBit (S :: rest) x = X_S(x) * (1 - oddMaxBit rest x)`. -/
def oddMaxBit {n : ℕ} : List (Finset (Fin n)) → BooleanFunction n
  | [] => fun _ ↦ false
  | S :: rest => fun x ↦ if ∀ i ∈ S, x i = true then !(oddMaxBit rest x) else false

/-- Polynomial identity for `ODD-MAX-BIT` on monomials:
`OMB(X_{S₁}, ..., X_{S_k})(x) = ∑_{j=0}^{k-1} (-1)^j ∏_{r ≤ j} X_{S_r}(x)`. -/
theorem bitVal_oddMaxBit {n : ℕ} (L : List (Finset (Fin n))) (x : BitString n) :
    bitVal ℝ (oddMaxBit L x) =
      ∑ j : Fin L.length, (-1 : ℝ) ^ (j : ℕ) *
        ∏ r : Fin L.length with r ≤ j, monomial ℝ (L.get r) x := by
  induction L with
  | nil => simp [oddMaxBit]
  | cons S rest ih =>
    simp only [oddMaxBit, List.length_cons]
    have hsplit : (∑ j : Fin (rest.length + 1), (-1 : ℝ) ^ (j : ℕ) *
        ∏ r : Fin (rest.length + 1) with r ≤ j, monomial ℝ ((S :: rest).get r) x) =
        monomial ℝ S x - monomial ℝ S x *
          ∑ j : Fin rest.length, (-1 : ℝ) ^ (j : ℕ) *
            ∏ r : Fin rest.length with r ≤ j, monomial ℝ (rest.get r) x := by
      rw [Fin.sum_univ_succ]
      have h0 : (-1 : ℝ) ^ ((0 : Fin (rest.length + 1)) : ℕ) *
          ∏ r : Fin (rest.length + 1) with r ≤ 0, monomial ℝ ((S :: rest).get r) x =
          monomial ℝ S x := by
        have hf0 : (Finset.univ.filter fun r : Fin (rest.length + 1) ↦ r ≤ 0) = {0} := by
          ext r; simp
        rw [hf0, Finset.prod_singleton]
        simp
      rw [h0, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hprod : (∏ r : Fin (rest.length + 1) with r ≤ j.succ,
          monomial ℝ ((S :: rest).get r) x) =
          monomial ℝ S x * ∏ r : Fin rest.length with r ≤ j, monomial ℝ (rest.get r) x := by
        have h0mem : (0 : Fin (rest.length + 1)) ∈
            Finset.univ.filter (fun r : Fin (rest.length + 1) ↦ r ≤ j.succ) := by
          simp
        rw [← Finset.mul_prod_erase _ _ h0mem]
        congr 1
        refine Finset.prod_bij (fun r hr ↦ r.pred (Finset.mem_erase.mp hr).1) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_erase, Finset.mem_filter] at hr
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hle := hr.2.2
          cases r using Fin.cases with
          | zero => exact absurd rfl hr.1
          | succ r' => simpa using hle
        · intro r₁ hr₁ r₂ hr₂ hpred
          have h1 := (Finset.mem_erase.mp hr₁).1
          have h2 := (Finset.mem_erase.mp hr₂).1
          rw [← Fin.succ_pred r₁ h1, ← Fin.succ_pred r₂ h2, hpred]
        · intro r' hr'
          rw [Finset.mem_filter] at hr'
          refine ⟨r'.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero r',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_le_succ_iff.mpr hr'.2⟩⟩, by simp⟩
        · intro r hr
          have h1 := (Finset.mem_erase.mp hr).1
          cases r using Fin.cases with
          | zero => exact absurd rfl h1
          | succ r' => simp
      rw [hprod, Fin.val_succ, pow_succ]
      ring
    rw [hsplit, ← ih, monomial_apply]
    split_ifs with hS
    · rw [bitVal_not]; ring
    · simp

/-- **Claim `mbs(f)=1`** (`arXiv:2406.07859`, Appendix B.1):
if `mbs(f) = 1` and `f(0^n) = 0`, then there exists `x ≠ 0^n` with `f(x) = 1` such that
`f(y) = 0` for every `y` with `¬(x ≤ y)`. -/
theorem exists_min_true_of_monotoneBlockSensitivity_eq_one {n : ℕ} {f : BooleanFunction n}
    (hmbs : monotoneBlockSensitivity f = 1) (hf0 : f (fun _ ↦ false) = false) :
    ∃ x : BitString n, 0 < weight x ∧ f x = true ∧ ∀ y : BitString n, ¬(x ≤ y) → f y = false := by
  classical
  have hnc : ∃ u, f u = true := by
    by_contra hall
    push Not at hall
    have hconst : ∀ u v, f u = f v := fun u v ↦ by
      rw [Bool.eq_false_iff.mpr (hall u), Bool.eq_false_iff.mpr (hall v)]
    have h0 := (monotoneBlockSensitivity_eq_zero_iff f).mpr hconst
    omega
  obtain ⟨u0, hu0⟩ := hnc
  have hne : (Finset.univ.filter fun u : BitString n ↦ f u = true).Nonempty :=
    ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
  obtain ⟨x, hxmem, hxmin⟩ := Finset.exists_min_image _ weight hne
  have hfx : f x = true := (Finset.mem_filter.mp hxmem).2
  have hx_pos : 0 < weight x := by
    by_contra h0w
    have hw0 : weight x = 0 := Nat.eq_zero_of_not_pos h0w
    have hx0 : x = fun _ ↦ false := funext fun i ↦ by
      cases hi : x i
      · rfl
      · have hcard : 0 < (suppCoords x).card := Finset.card_pos.mpr ⟨i, mem_suppCoords.mpr hi⟩
        rw [card_suppCoords, hw0] at hcard
        omega
    rw [hx0, hf0] at hfx
    exact Bool.false_ne_true hfx
  refine ⟨x, hx_pos, hfx, fun y hnotle ↦ ?_⟩
  by_contra hfy_ne
  have hfy : f y = true := by cases h : f y <;> simp_all
  let w : BitString n := fun i ↦ x i && y i
  have hwx : w ≤ x := fun i ↦ by cases hx : x i <;> cases hy : y i <;> simp [w, hx, hy]
  have hw_lt : weight w < weight x := by
    have hstrict : ∃ i, w i = false ∧ x i = true := by
      have hex : ∃ i, ¬(x i ≤ y i) := by
        by_contra hall; push Not at hall; exact hnotle hall
      obtain ⟨i, hi⟩ := hex
      have hxi : x i = true := by
        cases hx : x i
        · exact absurd (by rw [hx]; exact Bool.false_le _) hi
        · rfl
      have hyi : y i = false := by
        cases hy : y i
        · rfl
        · exact absurd (by rw [hy]; exact Bool.le_true _) hi
      exact ⟨i, by simp [w, hxi, hyi], hxi⟩
    obtain ⟨i, hwi, hxi⟩ := hstrict
    have hsub : suppCoords w ⊂ suppCoords x := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, mem_suppCoords.mpr hxi, by simp [hwi]⟩
      · intro j hj
        rw [mem_suppCoords] at hj ⊢
        cases hxj : x j
        · have h := hwx j; rw [hj, hxj] at h; exact absurd h (show ¬(true ≤ false) by decide)
        · rfl
    simpa [card_suppCoords] using Finset.card_lt_card hsub
  have hfw : f w = false := by
    by_contra hfw1
    have hfwt : f w = true := by cases h : f w <;> simp_all
    have hle := hxmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwt⟩)
    omega
  let B₁ : Block n := Finset.univ.filter fun i ↦ x i = true ∧ w i = false
  let B₂ : Block n := Finset.univ.filter fun i ↦ y i = true ∧ w i = false
  have hB1 : IsMonotoneSensitiveBlock f w B₁ := by
    refine ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2.2, ?_⟩
    have hflip : flipBlock B₁ w = x := by
      funext i; cases hxi : x i <;> cases hyi : y i <;>
        simp [B₁, w, hxi, hyi]
    rw [isSensitiveBlock_iff, hflip, hfx, hfw]; decide
  have hB2 : IsMonotoneSensitiveBlock f w B₂ := by
    refine ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2.2, ?_⟩
    have hflip : flipBlock B₂ w = y := by
      funext i; cases hxi : x i <;> cases hyi : y i <;>
        simp [B₂, w, hxi, hyi]
    rw [isSensitiveBlock_iff, hflip, hfy, hfw]; decide
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    have hw1 : w i = true := by simp [w, h1.1, h2.1]
    exact Bool.false_ne_true (h1.2.symm.trans hw1)
  have hne12 : B₁ ≠ B₂ := fun h ↦ by
    rw [h, disjoint_self, Finset.bot_eq_empty] at hdisj
    have h2 := hB2.2
    rw [isSensitiveBlock_iff, hdisj, flipBlock_empty] at h2
    exact h2 rfl
  have hfam : IsMonotoneSensitiveFamily f w {B₁, B₂} := by
    refine ⟨fun C hC ↦ ?_, fun P hP Q hQ hPQ ↦ ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hC
      · exact hB1
      · rw [Finset.mem_singleton.mp hC]; exact hB2
    · rcases Finset.mem_insert.mp hP with rfl | hP <;>
        rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact absurd rfl hPQ
      · rw [Finset.mem_singleton.mp hQ]; exact hdisj
      · rw [Finset.mem_singleton.mp hP]; exact hdisj.symm
      · rw [Finset.mem_singleton.mp hP, Finset.mem_singleton.mp hQ] at hPQ
        exact absurd rfl hPQ
  have h2 : 2 ≤ monotoneBlockSensitivity f := by
    have hcard : ({B₁, B₂} : Finset (Block n)).card = 2 := Finset.card_pair hne12
    rw [← hcard]
    exact (card_le_monotoneBlockSensitivityAt hfam).trans
      (monotoneBlockSensitivityAt_le_monotoneBlockSensitivity f w)
  omega

/-- **Lemma (Appendix B.1)** (`arXiv:2406.07859`, L1322-1338):
if `mbs(f) ≤ 1`, then `f` equals `oddMaxBit L` or `fun x ↦ !oddMaxBit L x` for some nonempty list
`L` of subsets of `Fin n`. -/
theorem exists_oddMaxBit_of_monotoneBlockSensitivity_le_one :
    ∀ {n : ℕ} (f : BooleanFunction n), monotoneBlockSensitivity f ≤ 1 →
      ∃ L : List (Finset (Fin n)), L ≠ [] ∧
        (f = oddMaxBit L ∨ f = fun x ↦ !oddMaxBit L x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hmbs
    by_cases h0 : monotoneBlockSensitivity f = 0
    · have hconst := (monotoneBlockSensitivity_eq_zero_iff f).mp h0
      cases hval : f (fun _ ↦ false)
      · refine ⟨[∅], by simp, Or.inr ?_⟩
        funext x
        rw [hconst x (fun _ ↦ false), hval]
        simp [oddMaxBit]
      · refine ⟨[∅], by simp, Or.inl ?_⟩
        funext x
        rw [hconst x (fun _ ↦ false), hval]
        simp [oddMaxBit]
    · have hmbs1 : monotoneBlockSensitivity f = 1 := by omega
      suffices hfalse : ∀ g : BooleanFunction n, monotoneBlockSensitivity g = 1 →
          g (fun _ ↦ false) = false →
          ∃ L : List (Finset (Fin n)), L ≠ [] ∧ g = oddMaxBit L by
        cases hf0 : f (fun _ ↦ false)
        · obtain ⟨L, hLne, hL⟩ := hfalse f hmbs1 hf0
          exact ⟨L, hLne, Or.inl hL⟩
        · have hmbs_not : monotoneBlockSensitivity (fun x ↦ !f x) = 1 := by
            rw [monotoneBlockSensitivity_not]; exact hmbs1
          obtain ⟨L, hLne, hL⟩ := hfalse (fun x ↦ !f x) hmbs_not (by simp [hf0])
          refine ⟨L, hLne, Or.inr ?_⟩
          funext x
          have hx := congrFun hL x
          rw [← hx, Bool.not_not]
      intro g hgmbs hg0
      obtain ⟨x, hx_pos, hgx, hzero⟩ := exists_min_true_of_monotoneBlockSensitivity_eq_one hgmbs hg0
      have hsub_lt : n - weight x < n := by
        have := weight_le_length x; omega
      let r : BooleanFunction (n - weight x) := fun u ↦ !restrictOnSupport g x u
      have hrmbs : monotoneBlockSensitivity r ≤ 1 := by
        rw [show r = fun u ↦ !restrictOnSupport g x u from rfl, monotoneBlockSensitivity_not]
        exact (monotoneBlockSensitivity_restrictOnSupport_le g x).trans (le_of_eq hgmbs)
      obtain ⟨L', hL'ne, hL'⟩ := ih (n - weight x) hsub_lt r hrmbs
      let liftL (M : List (Finset (Fin (n - weight x)))) : List (Finset (Fin n)) :=
        M.map fun T ↦ T.map (zeroEmb x)
      have hlift_eval : ∀ (M : List (Finset (Fin (n - weight x)))) (u : BitString (n - weight x)),
          oddMaxBit (liftL M) (embedZero x u) = oddMaxBit M u := by
        intro M u
        induction M with
        | nil => simp [liftL, oddMaxBit]
        | cons T rest ihM =>
          simp only [liftL, List.map_cons, oddMaxBit]
          have hcond : (∀ i ∈ T.map (zeroEmb x), embedZero x u i = true) ↔
              (∀ k ∈ T, u k = true) := by
            constructor
            · intro h k hk
              rw [← embedZero_apply_zeroEmb x u k]
              exact h (zeroEmb x k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
            · intro h i hi
              obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
              rw [embedZero_apply_zeroEmb]
              exact h k hk
          by_cases hT : ∀ k ∈ T, u k = true
          · have hT' := hcond.mpr hT
            split_ifs
            exact congrArg Bool.not ihM
          · have hT' : ¬∀ i ∈ T.map (zeroEmb x), embedZero x u i = true := fun h ↦ hT (hcond.mp h)
            split_ifs
            rfl
      have hr0 : r (fun _ ↦ false) = false := by
        simp [r, restrictOnSupport_false, hgx]
      have hr_omb : ∃ M : List (Finset (Fin (n - weight x))), r = oddMaxBit M := by
        rcases hL' with hEq | hEq
        · exact ⟨L', hEq⟩
        · cases L' with
          | nil => exact absurd rfl hL'ne
          | cons T rest =>
            have hT0 : oddMaxBit (T :: rest) (fun _ ↦ false) = true := by
              have h0 := congrFun hEq (fun _ ↦ false)
              rw [hr0] at h0
              cases hval : oddMaxBit (T :: rest) (fun _ ↦ false)
              · rw [hval] at h0; exact absurd h0 (by decide)
              · rfl
            have hTe : T = ∅ := by
              by_contra hTne
              obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
              have hnot : ¬(∀ j ∈ T, (fun _ : Fin (n - weight x) ↦ false) j = true) :=
                fun h ↦ Bool.false_ne_true (h k hk)
              dsimp only [oddMaxBit] at hT0
              simp only [hnot, ↓reduceIte] at hT0
              exact Bool.false_ne_true hT0
            subst hTe
            refine ⟨rest, ?_⟩
            funext u
            rw [hEq]
            simp [oddMaxBit]
      obtain ⟨M, hM⟩ := hr_omb
      refine ⟨suppCoords x :: liftL M, by simp, ?_⟩
      funext y
      by_cases hxy : x ≤ y
      · have hcond : ∀ i ∈ suppCoords x, y i = true := fun i hi ↦ by
          have hxi := mem_suppCoords.mp hi
          cases hyi : y i
          · have h := hxy i; rw [hxi, hyi] at h; exact absurd h (show ¬(true ≤ false) by decide)
          · rfl
        obtain ⟨u, rfl⟩ := exists_embedZero_eq_of_le hxy
        dsimp only [oddMaxBit]
        split_ifs
        rw [hlift_eval]
        have hu := congrFun hM u
        simp only [r, restrictOnSupport_apply] at hu
        rw [← hu, Bool.not_not]
      · have hnot : ¬∀ i ∈ suppCoords x, y i = true := by
          intro h
          apply hxy
          intro i
          cases hxi : x i
          · exact Bool.false_le _
          · rw [h i (mem_suppCoords.mpr hxi)]
        simp only [oddMaxBit, hnot, ↓reduceIte]
        exact hzero y hxy

/-- If `mbs(f) ≤ 1`, then `MCC(f) = mbs(f)` (and hence `fmbs(f) = mbs(f)`). -/
theorem monotoneCertificate_eq_monotoneBlockSensitivity_of_le_one {n : ℕ}
    {f : BooleanFunction n} (hmbs : monotoneBlockSensitivity f ≤ 1) :
    monotoneCertificate f = monotoneBlockSensitivity f := by
  refine le_antisymm ?_ (monotoneBlockSensitivity_le_monotoneCertificate f)
  refine monotoneCertificate_le_iff.mpr fun x ↦ ?_
  rw [monotoneCertificateAt_eq_certificateComplexityAt_restrict]
  let h : BooleanFunction (n - weight x) := restrictOnSupport f x
  have hhmbs : monotoneBlockSensitivity h ≤ 1 :=
    (monotoneBlockSensitivity_restrictOnSupport_le f x).trans hmbs
  by_cases hh0 : monotoneBlockSensitivity h = 0
  · have hconst := (monotoneBlockSensitivity_eq_zero_iff h).mp hh0
    have hcert0 : IsCertificate h (fun _ ↦ false) ∅ := fun y _ ↦ hconst y _
    have hle : certificateComplexityAt h (fun _ ↦ false) ≤ 0 :=
      (certificateComplexityAt_le hcert0).trans_eq Finset.card_empty
    exact hle.trans (Nat.zero_le _)
  · have hh1 : monotoneBlockSensitivity h = 1 := by omega
    have hf1 : 1 ≤ monotoneBlockSensitivity f :=
      hh1 ▸ monotoneBlockSensitivity_restrictOnSupport_le f x
    suffices h1 : ∀ g : BooleanFunction (n - weight x),
        monotoneBlockSensitivity g = 1 → g (fun _ ↦ false) = false →
        certificateComplexityAt g (fun _ ↦ false) ≤ 1 by
      cases hval : h (fun _ ↦ false)
      · exact (h1 h hh1 hval).trans hf1
      · have hnot : certificateComplexityAt h (fun _ ↦ false) =
            certificateComplexityAt (fun u ↦ !h u) (fun _ ↦ false) :=
          (certificateComplexityAt_not h (fun _ ↦ false)).symm
        rw [hnot]
        exact (h1 (fun u ↦ !h u) (by rw [monotoneBlockSensitivity_not]; exact hh1)
          (by simp [hval])).trans hf1
    intro g hgmbs hg0
    obtain ⟨u, -, hgu, hu_zero⟩ := exists_min_true_of_monotoneBlockSensitivity_eq_one hgmbs hg0
    have hu_ne : ∃ k, u k = true := by
      by_contra hall
      push Not at hall
      have hu0 : u = fun _ ↦ false := funext fun k ↦ Bool.eq_false_iff.mpr (hall k)
      rw [hu0, hg0] at hgu
      exact Bool.false_ne_true hgu
    obtain ⟨k, hk⟩ := hu_ne
    have hcert : IsCertificate g (fun _ ↦ false) {k} := by
      intro y hy
      rw [hg0]
      apply hu_zero y
      intro hle
      have hyk := hy k (Finset.mem_singleton_self k)
      have h := hle k
      rw [hk, hyk] at h
      exact absurd h (show ¬(true ≤ false) by decide)
    exact (certificateComplexityAt_le hcert).trans_eq (Finset.card_singleton k)

end Papers.arxiv_2406_07859
