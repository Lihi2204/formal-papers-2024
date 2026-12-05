module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2411_18181.StrictOrderDefs

import Mathlib.Data.Rat.Sqrt
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Rational Homogeneity, Separation Witnesses, Cuts, and Pattern Subgroups

Formalizes ordered $k$-homogeneity of `(ℚ, <)`, the subgroup inclusions among the 5 canonical
reduct automorphism groups on `ℚ`, explicit separating automorphisms (`negRatPerm`, `cycCutPerm`,
`Equiv.swap 0 1`) proving distinctness of the 5 `ℚ`-definability spaces (`fig:Q-fig`), the
cut characterizations of `autC ℚ` and `autS ℚ` (Proposition 4), and rank-pattern subgroups
`patternSubgroup G k` from Semenov and Soprunov (*On a lattice of relational spaces (reducts)
for the order of integers*, `arXiv:2411.18181`).

## Main declarations

- `exists_autOrder_rat_map`: ordered $k$-homogeneity of `(ℚ, <)`.
- `autOrder_rat_le_autB`, `autOrder_rat_le_autC`, `autB_rat_le_autS`, `autC_rat_le_autS`,
  `autS_rat_le_top`: subgroup inclusions of the `ℚ`-reduct automorphism groups.
- `negRatPerm`, `cycCutPerm`, strict inclusions, and pairwise distinctness of
  `ratSpaceEq`, `ratSpaceS`, `ratSpaceB`, `ratSpaceC`, `ratSpaceOrder`.
- `IsRatCut`, `mem_autC_rat_iff`, `mem_autS_rat_iff_autC_or_neg`, `proposition4`: cut
  characterizations of `autC ℚ` and `autS ℚ`.
- `rankPerm`, `patternSubgroup`, `eqOn_finset_of_patternSubgroup`,
  `eq_top_of_forall_patternSubgroup_eq_top`, `eq_autOrder_of_patternSubgroup_two_eq_bot`,
  `patternSubgroup_two_eq_top_of_ne`, `eq_autB_of_le`: order-pattern subgroups on `Fin k` and
  degree-2 base classification lemmas.

## Source correspondence

- `main.tex:103-112`, `Qa.png`: distinctness and Hasse diagram of the 5 `ℚ`-definability spaces.
- `main.tex:274-280`: pattern-subgroup framework for Proposition 2 (`q-sen`).
- `main.tex:474-490`: Proposition 4, cut characterization of `Γ(ℚ, S)`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2411_18181

open Set

/-! ### 1. Ordered `k`-Homogeneity and Subgroup Inclusions on `ℚ` -/

section HomogeneityAndInclusions

private lemma exists_autOrder_rat_add (c : ℚ) :
    ∃ g ∈ autOrder ℚ, ∀ q : ℚ, g q = q + c := by
  refine ⟨Equiv.addRight c, mem_autOrder_iff.mpr fun a b hab ↦ ?_, fun _ ↦ rfl⟩
  change a + c < b + c
  linarith

private lemma exists_autOrder_rat_fix_le {M c d : ℚ} (hc : M < c) (hd : M < d) :
    ∃ g ∈ autOrder ℚ, (∀ q ≤ M, g q = q) ∧ g c = d := by
  let r₁ : ℚ := (d - M) / (c - M)
  let r₂ : ℚ := (c - M) / (d - M)
  have hcM : 0 < c - M := sub_pos.mpr hc
  have hdM : 0 < d - M := sub_pos.mpr hd
  have hr₁ : 0 < r₁ := div_pos hdM hcM
  have hr₂ : 0 < r₂ := div_pos hcM hdM
  have hr₁₂ : r₁ * r₂ = 1 := by
    dsimp [r₁, r₂]
    rw [div_mul_div_comm, mul_comm (d - M), div_self (mul_ne_zero hcM.ne' hdM.ne')]
  have hr₂₁ : r₂ * r₁ = 1 := mul_comm r₁ r₂ ▸ hr₁₂
  let f : ℚ → ℚ := fun q ↦ if q ≤ M then q else M + r₁ * (q - M)
  let fInv : ℚ → ℚ := fun q ↦ if q ≤ M then q else M + r₂ * (q - M)
  have hf_le : ∀ q : ℚ, f q ≤ M ↔ q ≤ M := by
    intro q
    dsimp [f]
    split_ifs with hq
    · exact iff_of_true hq hq
    · have hgt : M < M + r₁ * (q - M) :=
        lt_add_of_pos_right M (mul_pos hr₁ (sub_pos.mpr (lt_of_not_ge hq)))
      exact iff_of_false hgt.not_ge hq
  have hfInv_le : ∀ q : ℚ, fInv q ≤ M ↔ q ≤ M := by
    intro q
    dsimp [fInv]
    split_ifs with hq
    · exact iff_of_true hq hq
    · have hgt : M < M + r₂ * (q - M) :=
        lt_add_of_pos_right M (mul_pos hr₂ (sub_pos.mpr (lt_of_not_ge hq)))
      exact iff_of_false hgt.not_ge hq
  have hleft : Function.LeftInverse fInv f := by
    intro q
    by_cases hq : q ≤ M
    · have hfq : f q = q := by dsimp [f]; split_ifs; rfl
      rw [hfq]
      dsimp [fInv]
      split_ifs; rfl
    · have hnfq : ¬ f q ≤ M := fun h ↦ hq ((hf_le q).mp h)
      dsimp [fInv]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnfq h).elim]
      dsimp [f]
      rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim,
        add_sub_cancel_left, ← mul_assoc, hr₂₁, one_mul, add_sub_cancel]
  have hright : Function.RightInverse fInv f := by
    intro q
    by_cases hq : q ≤ M
    · have hfq : fInv q = q := by dsimp [fInv]; split_ifs; rfl
      rw [hfq]
      dsimp [f]
      split_ifs; rfl
    · have hnfq : ¬ fInv q ≤ M := fun h ↦ hq ((hfInv_le q).mp h)
      dsimp [f]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnfq h).elim]
      dsimp [fInv]
      rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim,
        add_sub_cancel_left, ← mul_assoc, hr₁₂, one_mul, add_sub_cancel]
  let g : Equiv.Perm ℚ := ⟨f, fInv, hleft, hright⟩
  refine ⟨g, mem_autOrder_iff.mpr fun x y hxy ↦ ?_,
    fun q hq ↦ by dsimp [g, f]; split_ifs; rfl, ?_⟩
  · change f x < f y
    dsimp [f]
    split_ifs with hx hy hy
    · exact hxy
    · exact lt_of_le_of_lt hx
        (lt_add_of_pos_right M (mul_pos hr₁ (sub_pos.mpr (lt_of_not_ge hy))))
    · exact absurd (hxy.le.trans hy) hx
    · exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy M) hr₁) M
  · change f c = d
    dsimp [f, r₁]
    rw [ite_eq_right_iff.mpr fun h ↦ (hc.not_ge h).elim,
      div_mul_cancel₀ _ hcM.ne', add_sub_cancel]

/-- `(ℚ, <)` is ordered $k$-homogeneous: any two strictly monotone `k`-tuples in `ℚ` are mapped
to one another by an order automorphism in `autOrder ℚ`. -/
theorem exists_autOrder_rat_map {k : ℕ} {a b : Fin k → ℚ}
    (ha : StrictMono a) (hb : StrictMono b) :
    ∃ g ∈ autOrder ℚ, ∀ i : Fin k, g (a i) = b i := by
  induction k with
  | zero => exact ⟨1, (autOrder ℚ).one_mem, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    let a' : Fin n → ℚ := a ∘ Fin.castSucc
    let b' : Fin n → ℚ := b ∘ Fin.castSucc
    have ha' : StrictMono a' := fun i j hij ↦ ha hij
    have hb' : StrictMono b' := fun i j hij ↦ hb hij
    obtain ⟨g₀, hg₀, hmap₀⟩ := ih ha' hb'
    cases n with
    | zero =>
      obtain ⟨h, hh, hadd⟩ := exists_autOrder_rat_add (b 0 - g₀ (a 0))
      refine ⟨h * g₀, (autOrder ℚ).mul_mem hh hg₀, fun i ↦ ?_⟩
      fin_cases i
      change h (g₀ (a 0)) = b 0
      rw [hadd]
      ring
    | succ m =>
      let M : ℚ := b (Fin.last m).castSucc
      have hg₀_sm : StrictMono g₀ := mem_autOrder_iff.mp hg₀
      have hM : M = g₀ (a (Fin.last m).castSucc) := (hmap₀ (Fin.last m)).symm
      have hc : M < g₀ (a (Fin.last (m + 1))) := by
        rw [hM]
        exact hg₀_sm (ha (Fin.castSucc_lt_last (Fin.last m)))
      have hd : M < b (Fin.last (m + 1)) := hb (Fin.castSucc_lt_last (Fin.last m))
      obtain ⟨h, hh, hfix, hlast⟩ := exists_autOrder_rat_fix_le hc hd
      refine ⟨h * g₀, (autOrder ℚ).mul_mem hh hg₀, fun i ↦ ?_⟩
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast j =>
        rw [Equiv.Perm.mul_apply]
        change h (g₀ (a' j)) = b' j
        rw [hmap₀ j]
        exact hfix _ (hb'.monotone (Fin.le_last j))

/-- Every order automorphism of `ℚ` preserves betweenness `B`. -/
theorem autOrder_rat_le_autB : autOrder ℚ ≤ autB ℚ := by
  intro g hg
  have hsm : StrictMono g := mem_autOrder_iff.mp hg
  rw [mem_autB_iff]
  intro a b c
  simp only [betweenRel_iff, hsm.lt_iff_lt]

/-- Every order automorphism of `ℚ` preserves cyclic order `C`. -/
theorem autOrder_rat_le_autC : autOrder ℚ ≤ autC ℚ := by
  intro g hg
  have hsm : StrictMono g := mem_autOrder_iff.mp hg
  rw [mem_autC_iff]
  intro a b c
  simp only [cycleRel_iff, hsm.lt_iff_lt]

/-- Every betweenness automorphism of `ℚ` preserves separation `S`. -/
theorem autB_rat_le_autS : autB ℚ ≤ autS ℚ := by
  intro g hg
  rw [mem_autB_iff] at hg
  rw [mem_autS_iff]
  intro a b c d
  simp only [sepRel_iff, hg]

/-- Every cyclic-order automorphism of `ℚ` preserves separation `S`. -/
theorem autC_rat_le_autS : autC ℚ ≤ autS ℚ := by
  intro g hg
  rw [mem_autC_iff] at hg
  rw [mem_autS_iff]
  intro a b c d
  simp only [sepRel_iff_cycleRel, hg]

/-- `autS ℚ ≤ ⊤`. -/
theorem autS_rat_le_top : autS ℚ ≤ ⊤ := le_top

end HomogeneityAndInclusions

/-! ### 2. Separation Witnesses and Distinctness of the 5 `ℚ`-Spaces -/

section SeparationAndDistinctness

private lemma cycleRel_asymm {x y z : ℚ} (h1 : cycleRel x y z) (h2 : cycleRel x z y) : False := by
  rw [cycleRel_iff] at h1 h2
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith

private lemma cycleRel_or_swap {a b c : ℚ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    cycleRel a b c ∨ cycleRel a c b := by
  rw [cycleRel_iff, cycleRel_iff]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hca with h3 | h3
  · exfalso; linarith
  · exact Or.inl (Or.inl ⟨h1, h2⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨h3, h1⟩))
  · exact Or.inr (Or.inl ⟨h3, h2⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h3⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  · exfalso; linarith

private lemma autC_of_fwd {f : Equiv.Perm ℚ}
    (hfwd : ∀ a b c : ℚ, cycleRel a b c → cycleRel (f a) (f b) (f c)) :
    f ∈ autC ℚ := by
  rw [mem_autC_iff]
  intro a b c
  refine ⟨fun hfc ↦ ?_, hfwd a b c⟩
  have hne : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    rcases cycleRel_iff.mp hfc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h ↦ h1.ne (congrArg f h), fun h ↦ h2.ne (congrArg f h),
        fun h ↦ (h1.trans h2).ne' (congrArg f h)⟩
    · exact ⟨fun h ↦ (h1.trans h2).ne' (congrArg f h), fun h ↦ h1.ne (congrArg f h),
        fun h ↦ h2.ne (congrArg f h)⟩
    · exact ⟨fun h ↦ h2.ne (congrArg f h), fun h ↦ (h1.trans h2).ne' (congrArg f h),
        fun h ↦ h1.ne (congrArg f h)⟩
  rcases cycleRel_or_swap hne.1 hne.2.1 hne.2.2 with h | h
  · exact h
  · exact absurd (hfwd a c b h) (fun h' ↦ cycleRel_asymm hfc h')

/-- Order-reversing negation permutation `q ↦ -q` on `ℚ`. -/
def negRatPerm : Equiv.Perm ℚ := Equiv.neg ℚ

/-- Evaluation lemma for `negRatPerm`. -/
@[simp] theorem negRatPerm_apply (q : ℚ) : negRatPerm q = -q := by
  rw [negRatPerm]; rfl

/-- `negRatPerm` preserves betweenness `B` on `ℚ`. -/
theorem negRatPerm_mem_autB : negRatPerm ∈ autB ℚ := by
  rw [mem_autB_iff]
  intro a b c
  simp only [betweenRel_iff, negRatPerm_apply, neg_lt_neg_iff]
  tauto

/-- `negRatPerm` preserves separation `S` on `ℚ`. -/
theorem negRatPerm_mem_autS : negRatPerm ∈ autS ℚ :=
  autB_rat_le_autS negRatPerm_mem_autB

/-- `negRatPerm` does not preserve cyclic order `C` on `ℚ`. -/
theorem negRatPerm_notMem_autC : negRatPerm ∉ autC ℚ := by
  intro h
  have hc := (mem_autC_iff.mp h 0 1 2).mpr (by simp [cycleRel_iff])
  simp only [cycleRel_iff, negRatPerm_apply] at hc
  norm_num at hc

/-- `negRatPerm` does not preserve `<` on `ℚ`. -/
theorem negRatPerm_notMem_autOrder : negRatPerm ∉ autOrder ℚ := by
  intro h
  have hlt := mem_autOrder_iff.mp h 0 1 zero_lt_one
  simp only [negRatPerm_apply] at hlt
  norm_num at hlt

private lemma rat_mul_self_ne_two (q : ℚ) : q * q ≠ 2 := by
  intro h
  have hsq : Rat.sqrt 2 * Rat.sqrt 2 = 2 := (Rat.exists_mul_self 2).mp ⟨q, h⟩
  norm_num at hsq

private def sqrt2CutL : Set ℚ := { q : ℚ | q < 0 ∨ q * q < 2 }
private def sqrt2CutR : Set ℚ := { q : ℚ | 0 < q ∧ 2 < q * q }

private lemma mem_sqrt2CutL_or_R (q : ℚ) : q ∈ sqrt2CutL ∨ q ∈ sqrt2CutR := by
  by_cases hq : q < 0
  · exact Or.inl (Or.inl hq)
  · push Not at hq
    rcases eq_or_lt_of_le hq with rfl | hpos
    · exact Or.inl (Or.inr (by norm_num))
    · rcases lt_trichotomy (q * q) 2 with hlt | heq | hgt
      · exact Or.inl (Or.inr hlt)
      · exact absurd heq (rat_mul_self_ne_two q)
      · exact Or.inr ⟨hpos, hgt⟩

private lemma sqrt2CutL_lt_R {a b : ℚ} (ha : a ∈ sqrt2CutL) (hb : b ∈ sqrt2CutR) : a < b := by
  rcases hb with ⟨hbpos, hb2⟩
  rcases ha with ha0 | ha2
  · exact ha0.trans hbpos
  · by_cases ha0 : a ≤ 0
    · exact ha0.trans_lt hbpos
    · push Not at ha0
      have hdiff : 0 < (b - a) * (b + a) := by
        have heq : (b - a) * (b + a) = b * b - a * a := by ring
        rw [heq]
        linarith
      exact sub_pos.mp (pos_of_mul_pos_left hdiff (add_pos hbpos ha0).le)

private lemma mem_sqrt2CutR_of_not_L {q : ℚ} (hq : q ∉ sqrt2CutL) : q ∈ sqrt2CutR :=
  (mem_sqrt2CutL_or_R q).resolve_left hq

private lemma not_mem_sqrt2CutL_of_R {q : ℚ} (hq : q ∈ sqrt2CutR) : q ∉ sqrt2CutL :=
  fun ha ↦ (sqrt2CutL_lt_R ha hq).false

private instance : Nonempty { q : ℚ // q ∈ sqrt2CutL } :=
  ⟨⟨0, Or.inr (by norm_num)⟩⟩

private instance : Nonempty { q : ℚ // q ∈ sqrt2CutR } :=
  ⟨⟨2, by norm_num, by norm_num⟩⟩

private instance : DenselyOrdered { q : ℚ // q ∈ sqrt2CutL } where
  dense := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    refine ⟨⟨(a + b) / 2, ?_⟩, ?_, ?_⟩
    · have hmb : (a + b) / 2 < b := by change a < b at hab; linarith
      rcases hb with hb0 | hb2
      · exact Or.inl (hmb.trans hb0)
      · by_cases hm0 : (a + b) / 2 < 0
        · exact Or.inl hm0
        · push Not at hm0
          exact Or.inr (lt_trans (mul_self_lt_mul_self hm0 hmb) hb2)
    · change a < (a + b) / 2; change a < b at hab; linarith
    · change (a + b) / 2 < b; change a < b at hab; linarith

private instance : DenselyOrdered { q : ℚ // q ∈ sqrt2CutR } where
  dense := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    refine ⟨⟨(a + b) / 2, ?_⟩, ?_, ?_⟩
    · have ham : a < (a + b) / 2 := by change a < b at hab; linarith
      have hmpos : 0 < (a + b) / 2 := ha.1.trans ham
      exact ⟨hmpos, ha.2.trans (mul_self_lt_mul_self ha.1.le ham)⟩
    · change a < (a + b) / 2; change a < b at hab; linarith
    · change (a + b) / 2 < b; change a < b at hab; linarith

private instance : NoMinOrder { q : ℚ // q ∈ sqrt2CutL } where
  exists_lt := by
    rintro ⟨a, _⟩
    refine ⟨⟨min a 0 - 1, Or.inl (by linarith [min_le_right a 0])⟩, ?_⟩
    change min a 0 - 1 < a
    linarith [min_le_left a 0]

private instance : NoMaxOrder { q : ℚ // q ∈ sqrt2CutL } where
  exists_gt := by
    rintro ⟨a, ha⟩
    let m : ℚ := max a 0
    have hm2 : m * m < 2 := by
      rcases le_or_gt a 0 with ha0 | hapos
      · have hmeq : m = 0 := max_eq_right ha0
        rw [hmeq]; norm_num
      · have hmeq : m = a := max_eq_left hapos.le
        rw [hmeq]
        rcases ha with haneg | ha2
        · exact absurd hapos haneg.asymm
        · exact ha2
    have hm_lt2 : m < 2 := by
      by_contra hmge
      push Not at hmge
      have h4 : 4 ≤ m * m := by nlinarith
      linarith
    let eps : ℚ := (2 - m * m) / 5
    have heps_pos : 0 < eps := by dsimp [eps]; linarith
    have heps_lt1 : eps < 1 := by
      have hm2_nn : 0 ≤ m * m := mul_self_nonneg m
      dsimp [eps]
      linarith
    refine ⟨⟨m + eps, Or.inr ?_⟩, ?_⟩
    · have hprod : (m + eps) * (m + eps) = m * m + eps * (2 * m + eps) := by ring
      have h2m : 2 * m + eps < 5 := by linarith
      have hmul : eps * (2 * m + eps) < eps * 5 := mul_lt_mul_of_pos_left h2m heps_pos
      have h5 : eps * 5 = 2 - m * m := by dsimp [eps]; ring
      linarith
    · change a < m + eps
      exact lt_of_le_of_lt (le_max_left a 0) (lt_add_of_pos_right m heps_pos)

private instance : NoMaxOrder { q : ℚ // q ∈ sqrt2CutR } where
  exists_gt := by
    rintro ⟨a, ha⟩
    refine ⟨⟨a + 1, ha.1.trans (lt_add_one a), ?_⟩, ?_⟩
    · have hlt : a * a < (a + 1) * (a + 1) := mul_self_lt_mul_self ha.1.le (lt_add_one a)
      exact ha.2.trans hlt
    · change a < a + 1; linarith

private instance : NoMinOrder { q : ℚ // q ∈ sqrt2CutR } where
  exists_lt := by
    rintro ⟨b, hbpos, hb2⟩
    let a : ℚ := (b + 2 / b) / 2
    have h2b_lt : 2 / b < b := (div_lt_iff₀ hbpos).mpr (by linarith)
    have hapos : 0 < a := by
      have h2b_pos : 0 < 2 / b := div_pos (by norm_num) hbpos
      dsimp [a]; linarith
    have hab : a < b := by dsimp [a]; linarith
    have ha2 : 2 < a * a := by
      have hid : a * a - 2 = ((b - 2 / b) / 2) * ((b - 2 / b) / 2) := by
        dsimp [a]
        field_simp [hbpos.ne']
        ring
      have hdiff : 0 < (b - 2 / b) / 2 := by linarith
      have hsq : 0 < ((b - 2 / b) / 2) * ((b - 2 / b) / 2) := mul_pos hdiff hdiff
      linarith
    exact ⟨⟨a, hapos, ha2⟩, hab⟩

private noncomputable def sqrt2CutIso :
    { q : ℚ // q ∈ sqrt2CutL } ≃o { q : ℚ // q ∈ sqrt2CutR } :=
  Classical.choice (Order.iso_of_countable_dense _ _)

private noncomputable def cycCutFun (q : ℚ) : ℚ :=
  if h : q < 0 ∨ q * q < 2 then (sqrt2CutIso ⟨q, h⟩).1
  else (sqrt2CutIso.symm ⟨q, mem_sqrt2CutR_of_not_L h⟩).1

private lemma cycCutFun_of_L {q : ℚ} (hq : q ∈ sqrt2CutL) :
    cycCutFun q = (sqrt2CutIso ⟨q, hq⟩).1 := by
  dsimp [cycCutFun]
  split_ifs with h
  · rfl
  · exact absurd hq h

private lemma cycCutFun_of_R {q : ℚ} (hq : q ∈ sqrt2CutR) :
    cycCutFun q = (sqrt2CutIso.symm ⟨q, hq⟩).1 := by
  have hnot : ¬ (q < 0 ∨ q * q < 2) := not_mem_sqrt2CutL_of_R hq
  dsimp [cycCutFun]
  split_ifs
  rfl

private lemma cycCutFun_invol (q : ℚ) : cycCutFun (cycCutFun q) = q := by
  rcases mem_sqrt2CutL_or_R q with hL | hR
  · rw [cycCutFun_of_L hL]
    have hR' : (sqrt2CutIso ⟨q, hL⟩).1 ∈ sqrt2CutR := (sqrt2CutIso ⟨q, hL⟩).2
    rw [cycCutFun_of_R hR']
    exact congrArg Subtype.val (sqrt2CutIso.symm_apply_apply ⟨q, hL⟩)
  · rw [cycCutFun_of_R hR]
    have hL' : (sqrt2CutIso.symm ⟨q, hR⟩).1 ∈ sqrt2CutL := (sqrt2CutIso.symm ⟨q, hR⟩).2
    rw [cycCutFun_of_L hL']
    exact congrArg Subtype.val (sqrt2CutIso.apply_symm_apply ⟨q, hR⟩)

/-- Explicit cyclic-cut involution on `ℚ` swapping `{q | q < 0 ∨ q^2 < 2}` and
`{q | 0 < q ∧ 2 < q^2}` in an order-preserving way on each half. -/
noncomputable def cycCutPerm : Equiv.Perm ℚ where
  toFun := cycCutFun
  invFun := cycCutFun
  left_inv := cycCutFun_invol
  right_inv := cycCutFun_invol

private lemma cycCutPerm_of_L {q : ℚ} (hq : q ∈ sqrt2CutL) :
    cycCutPerm q = (sqrt2CutIso ⟨q, hq⟩).1 := by
  rw [cycCutPerm]; exact cycCutFun_of_L hq

private lemma cycCutPerm_of_R {q : ℚ} (hq : q ∈ sqrt2CutR) :
    cycCutPerm q = (sqrt2CutIso.symm ⟨q, hq⟩).1 := by
  rw [cycCutPerm]; exact cycCutFun_of_R hq

private lemma cycCutPerm_mem_R_of_L {q : ℚ} (hq : q ∈ sqrt2CutL) :
    cycCutPerm q ∈ sqrt2CutR := by
  rw [cycCutPerm_of_L hq]; exact (sqrt2CutIso ⟨q, hq⟩).2

private lemma cycCutPerm_mem_L_of_R {q : ℚ} (hq : q ∈ sqrt2CutR) :
    cycCutPerm q ∈ sqrt2CutL := by
  rw [cycCutPerm_of_R hq]; exact (sqrt2CutIso.symm ⟨q, hq⟩).2

private lemma cycCutPerm_strictMonoOn_L : StrictMonoOn cycCutPerm sqrt2CutL := by
  intro a ha b hb hab
  rw [cycCutPerm_of_L ha, cycCutPerm_of_L hb]
  exact sqrt2CutIso.strictMono hab

private lemma cycCutPerm_strictMonoOn_R : StrictMonoOn cycCutPerm sqrt2CutR := by
  intro a ha b hb hab
  rw [cycCutPerm_of_R ha, cycCutPerm_of_R hb]
  exact sqrt2CutIso.symm.strictMono hab

/-- `cycCutPerm` preserves cyclic order `C` on `ℚ`. -/
theorem cycCutPerm_mem_autC : cycCutPerm ∈ autC ℚ := by
  refine autC_of_fwd ?_
  have step : ∀ a b c : ℚ, a < b → b < c →
      cycleRel (cycCutPerm a) (cycCutPerm b) (cycCutPerm c) := by
    intro a b c hab hbc
    rcases mem_sqrt2CutL_or_R a with ha | ha <;>
      rcases mem_sqrt2CutL_or_R b with hb | hb <;>
      rcases mem_sqrt2CutL_or_R c with hc | hc
    · exact cycleRel_iff.mpr (Or.inl ⟨cycCutPerm_strictMonoOn_L ha hb hab,
        cycCutPerm_strictMonoOn_L hb hc hbc⟩)
    · exact cycleRel_iff.mpr (Or.inr (Or.inr ⟨sqrt2CutL_lt_R (cycCutPerm_mem_L_of_R hc)
        (cycCutPerm_mem_R_of_L ha), cycCutPerm_strictMonoOn_L ha hb hab⟩))
    · exact absurd (sqrt2CutL_lt_R hc hb) hbc.asymm
    · exact cycleRel_iff.mpr (Or.inr (Or.inl ⟨cycCutPerm_strictMonoOn_R hb hc hbc,
        sqrt2CutL_lt_R (cycCutPerm_mem_L_of_R hc) (cycCutPerm_mem_R_of_L ha)⟩))
    · exact absurd (sqrt2CutL_lt_R hb ha) hab.asymm
    · exact absurd (sqrt2CutL_lt_R hb ha) hab.asymm
    · exact absurd (sqrt2CutL_lt_R hc ha) (hab.trans hbc).asymm
    · exact cycleRel_iff.mpr (Or.inl ⟨cycCutPerm_strictMonoOn_R ha hb hab,
        cycCutPerm_strictMonoOn_R hb hc hbc⟩)
  intro a b c hc
  rcases cycleRel_iff.mp hc with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
  · exact step a b c hab hbc
  · exact cycleRel_rot.mpr (step b c a hbc hca)
  · exact cycleRel_rot.mp (step c a b hca hab)

/-- `cycCutPerm` preserves separation `S` on `ℚ`. -/
theorem cycCutPerm_mem_autS : cycCutPerm ∈ autS ℚ :=
  autC_rat_le_autS cycCutPerm_mem_autC

/-- `cycCutPerm` does not preserve betweenness `B` on `ℚ`. -/
theorem cycCutPerm_notMem_autB : cycCutPerm ∉ autB ℚ := by
  intro h
  have hb := (mem_autB_iff.mp h 0 1 2).mpr
    (betweenRel_iff.mpr (Or.inl ⟨zero_lt_one, one_lt_two⟩))
  have h0L : (0 : ℚ) ∈ sqrt2CutL := Or.inr (by norm_num)
  have h1L : (1 : ℚ) ∈ sqrt2CutL := Or.inr (by norm_num)
  have h2R : (2 : ℚ) ∈ sqrt2CutR := ⟨by norm_num, by norm_num⟩
  have h01 : cycCutPerm 0 < cycCutPerm 1 := cycCutPerm_strictMonoOn_L h0L h1L zero_lt_one
  have h20 : cycCutPerm 2 < cycCutPerm 0 :=
    sqrt2CutL_lt_R (cycCutPerm_mem_L_of_R h2R) (cycCutPerm_mem_R_of_L h0L)
  rcases betweenRel_iff.mp hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- `cycCutPerm` does not preserve `<` on `ℚ`. -/
theorem cycCutPerm_notMem_autOrder : cycCutPerm ∉ autOrder ℚ := by
  intro h
  exact cycCutPerm_notMem_autB (autOrder_rat_le_autB h)

/-- The transposition `Equiv.swap (0 : ℚ) 1` does not preserve separation `S` on `ℚ`. -/
theorem swap01_notMem_autS : Equiv.swap (0 : ℚ) 1 ∉ autS ℚ := by
  intro h
  have h0 : sepRel (-1 : ℚ) 0 1 2 := sepRel_iff.mpr
    ⟨Or.inl (betweenRel_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩)),
     Or.inr (betweenRel_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩))⟩
  have hs := (mem_autS_iff.mp h (-1) 0 1 2).mpr h0
  have hswm1 : Equiv.swap (0 : ℚ) 1 (-1) = -1 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hsw2 : Equiv.swap (0 : ℚ) 1 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  simp only [sepRel_iff, betweenRel_iff, hswm1, hsw2,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at hs
  rcases hs with ⟨_, h2⟩
  norm_num at h2

/-- `autOrder ℚ < autB ℚ`. -/
theorem autOrder_rat_ssubset_autB : autOrder ℚ < autB ℚ :=
  lt_of_le_not_ge autOrder_rat_le_autB
    fun h ↦ negRatPerm_notMem_autOrder (h negRatPerm_mem_autB)

/-- `autOrder ℚ < autC ℚ`. -/
theorem autOrder_rat_ssubset_autC : autOrder ℚ < autC ℚ :=
  lt_of_le_not_ge autOrder_rat_le_autC
    fun h ↦ cycCutPerm_notMem_autOrder (h cycCutPerm_mem_autC)

/-- `autB ℚ < autS ℚ`. -/
theorem autB_rat_ssubset_autS : autB ℚ < autS ℚ :=
  lt_of_le_not_ge autB_rat_le_autS
    fun h ↦ cycCutPerm_notMem_autB (h cycCutPerm_mem_autS)

/-- `autC ℚ < autS ℚ`. -/
theorem autC_rat_ssubset_autS : autC ℚ < autS ℚ :=
  lt_of_le_not_ge autC_rat_le_autS
    fun h ↦ negRatPerm_notMem_autC (h negRatPerm_mem_autS)

/-- `autS ℚ < ⊤`. -/
theorem autS_rat_ssubset_top : autS ℚ < ⊤ :=
  lt_of_le_not_ge autS_rat_le_top
    fun h ↦ swap01_notMem_autS (h (Subgroup.mem_top _))

/-- `autB ℚ ≠ autC ℚ`. -/
theorem autB_rat_ne_autC_rat : autB ℚ ≠ autC ℚ :=
  fun h ↦ negRatPerm_notMem_autC (h ▸ negRatPerm_mem_autB)

/-- Characterization of `autB ℚ`: every betweenness automorphism of `ℚ` is either strictly
increasing or strictly decreasing. -/
theorem mem_autB_rat_iff {h : Equiv.Perm ℚ} :
    h ∈ autB ℚ ↔ StrictMono h ∨ StrictAnti h := by
  have mono_of : ∀ f : Equiv.Perm ℚ, f ∈ autB ℚ → f 0 < f 1 → StrictMono f := by
    intro f hf h01 x y hxy
    let u : ℚ := min x 0 - 1
    let v : ℚ := max y 1 + 1
    have hu0 : u < 0 := by dsimp [u]; linarith [min_le_right x 0]
    have hux : u < x := by dsimp [u]; linarith [min_le_left x 0]
    have h1v : 1 < v := by dsimp [v]; linarith [le_max_right y 1]
    have hyv : y < v := by dsimp [v]; linarith [le_max_left y 1]
    have hb01 : betweenRel (f u) (f 0) (f 1) :=
      (mem_autB_iff.mp hf u 0 1).mpr (betweenRel_iff.mpr (Or.inl ⟨hu0, zero_lt_one⟩))
    have hfu0 : f u < f 0 := by
      rcases betweenRel_iff.mp hb01 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    have hb1v : betweenRel (f u) (f 1) (f v) :=
      (mem_autB_iff.mp hf u 1 v).mpr (betweenRel_iff.mpr (Or.inl ⟨hu0.trans zero_lt_one, h1v⟩))
    have hf1v : f 1 < f v := by
      have hfu1 := hfu0.trans h01
      rcases betweenRel_iff.mp hb1v with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · linarith
    have hfuv : f u < f v := (hfu0.trans h01).trans hf1v
    have hbuxv : betweenRel (f u) (f x) (f v) :=
      (mem_autB_iff.mp hf u x v).mpr (betweenRel_iff.mpr (Or.inl ⟨hux, hxy.trans hyv⟩))
    have hfxv : f x < f v := by
      rcases betweenRel_iff.mp hbuxv with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · linarith
    have hbxyv : betweenRel (f x) (f y) (f v) :=
      (mem_autB_iff.mp hf x y v).mpr (betweenRel_iff.mpr (Or.inl ⟨hxy, hyv⟩))
    rcases betweenRel_iff.mp hbxyv with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  constructor
  · intro hb
    rcases lt_or_gt_of_ne (h.injective.ne zero_ne_one) with h01 | h10
    · exact Or.inl (mono_of h hb h01)
    · refine Or.inr ?_
      have hnegB : Equiv.neg ℚ * h ∈ autB ℚ := (autB ℚ).mul_mem negRatPerm_mem_autB hb
      have hneg01 : (Equiv.neg ℚ * h) 0 < (Equiv.neg ℚ * h) 1 := by
        change -(h 0) < -(h 1)
        exact neg_lt_neg h10
      have hsm := mono_of (Equiv.neg ℚ * h) hnegB hneg01
      intro x y hxy
      have hlt : -(h x) < -(h y) := hsm hxy
      exact neg_lt_neg_iff.mp hlt
  · rintro (hsm | hsa)
    · rw [mem_autB_iff]
      intro a b c
      simp only [betweenRel_iff, hsm.lt_iff_lt]
    · rw [mem_autB_iff]
      intro a b c
      simp only [betweenRel_iff, hsa.lt_iff_gt]
      tauto

/-- `autB ℚ ⊓ autC ℚ = autOrder ℚ`. -/
theorem autB_rat_inf_autC_rat : autB ℚ ⊓ autC ℚ = autOrder ℚ := by
  refine le_antisymm ?_ (le_inf autOrder_rat_le_autB autOrder_rat_le_autC)
  intro h ⟨hB, hC⟩
  rcases mem_autB_rat_iff.mp hB with hsm | hsa
  · exact mem_autOrder_iff.mpr fun a b hab ↦ hsm hab
  · exfalso
    have hc := (mem_autC_iff.mp hC 0 1 2).mpr
      (cycleRel_iff.mpr (Or.inl ⟨zero_lt_one, one_lt_two⟩))
    have h21 : h 2 < h 1 := hsa one_lt_two
    have h10 : h 1 < h 0 := hsa zero_lt_one
    rcases cycleRel_iff.mp hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Any proper supergroup of `autOrder ℚ` inside `autB ℚ` equals `autB ℚ`. -/
theorem eq_autB_of_le {G : Subgroup (Equiv.Perm ℚ)} (hO : autOrder ℚ ≤ G)
    (hne : G ≠ autOrder ℚ) (hB : G ≤ autB ℚ) :
    G = autB ℚ := by
  refine le_antisymm hB ?_
  have hex : ∃ g ∈ G, g ∉ autOrder ℚ := by
    by_contra hnone; push Not at hnone; exact hne (le_antisymm hnone hO)
  obtain ⟨g, hg, hgno⟩ := hex
  have hg_anti : StrictAnti g := by
    rcases mem_autB_rat_iff.mp (hB hg) with hsm | hsa
    · exact absurd (mem_autOrder_iff.mpr fun a b hab ↦ hsm hab) hgno
    · exact hsa
  have hginv_anti : ∀ a b : ℚ, a < b → g⁻¹ b < g⁻¹ a := fun a b hab ↦ by
    by_contra hle; push Not at hle
    have hge := hg_anti.antitone hle
    have ha : g (g⁻¹ a) = a := g.apply_symm_apply a
    have hb : g (g⁻¹ b) = b := g.apply_symm_apply b
    rw [ha, hb] at hge
    linarith
  intro h hh
  rcases mem_autB_rat_iff.mp hh with hsm | hsa
  · exact hO (mem_autOrder_iff.mpr fun a b hab ↦ hsm hab)
  · have hprod : g⁻¹ * h ∈ autOrder ℚ := mem_autOrder_iff.mpr fun a b hab ↦ by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact hginv_anti (h b) (h a) (hsa hab)
    have heq : h = g * (g⁻¹ * h) := by simp
    rw [heq]
    exact G.mul_mem hg (hO hprod)

private lemma ne_of_autGroupSpace_ne
    {D₁ D₂ : @DefinabilitySpace FirstOrder.Language.strictOrder ℚ
        (FirstOrder.Language.strictOrderStructure ℚ)}
    (h : @DefinabilitySpace.autGroupSpace FirstOrder.Language.strictOrder ℚ
        (FirstOrder.Language.strictOrderStructure ℚ) D₁ ≠
      @DefinabilitySpace.autGroupSpace FirstOrder.Language.strictOrder ℚ
        (FirstOrder.Language.strictOrderStructure ℚ) D₂) :
    D₁ ≠ D₂ :=
  fun heq ↦ h (congrArg _ heq)

/-- `ratSpaceEq ≠ ratSpaceS`. -/
theorem ratSpaceEq_ne_ratSpaceS : ratSpaceEq ≠ ratSpaceS :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceEq, autGroupSpace_ratSpaceS]
    exact autS_rat_ssubset_top.ne')

/-- `ratSpaceEq ≠ ratSpaceB`. -/
theorem ratSpaceEq_ne_ratSpaceB : ratSpaceEq ≠ ratSpaceB :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceEq, autGroupSpace_ratSpaceB]
    exact (autB_rat_ssubset_autS.trans autS_rat_ssubset_top).ne')

/-- `ratSpaceEq ≠ ratSpaceC`. -/
theorem ratSpaceEq_ne_ratSpaceC : ratSpaceEq ≠ ratSpaceC :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceEq, autGroupSpace_ratSpaceC]
    exact (autC_rat_ssubset_autS.trans autS_rat_ssubset_top).ne')

/-- `ratSpaceEq ≠ ratSpaceOrder`. -/
theorem ratSpaceEq_ne_ratSpaceOrder : ratSpaceEq ≠ ratSpaceOrder :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceEq, autGroupSpace_ratSpaceOrder]
    exact (autOrder_rat_ssubset_autB.trans
      (autB_rat_ssubset_autS.trans autS_rat_ssubset_top)).ne')

/-- `ratSpaceS ≠ ratSpaceB`. -/
theorem ratSpaceS_ne_ratSpaceB : ratSpaceS ≠ ratSpaceB :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceS, autGroupSpace_ratSpaceB]
    exact autB_rat_ssubset_autS.ne')

/-- `ratSpaceS ≠ ratSpaceC`. -/
theorem ratSpaceS_ne_ratSpaceC : ratSpaceS ≠ ratSpaceC :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceS, autGroupSpace_ratSpaceC]
    exact autC_rat_ssubset_autS.ne')

/-- `ratSpaceS ≠ ratSpaceOrder`. -/
theorem ratSpaceS_ne_ratSpaceOrder : ratSpaceS ≠ ratSpaceOrder :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceS, autGroupSpace_ratSpaceOrder]
    exact (autOrder_rat_ssubset_autB.trans autB_rat_ssubset_autS).ne')

/-- `ratSpaceB ≠ ratSpaceC`. -/
theorem ratSpaceB_ne_ratSpaceC : ratSpaceB ≠ ratSpaceC :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceB, autGroupSpace_ratSpaceC]
    exact autB_rat_ne_autC_rat)

/-- `ratSpaceB ≠ ratSpaceOrder`. -/
theorem ratSpaceB_ne_ratSpaceOrder : ratSpaceB ≠ ratSpaceOrder :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceB, autGroupSpace_ratSpaceOrder]
    exact autOrder_rat_ssubset_autB.ne')

/-- `ratSpaceC ≠ ratSpaceOrder`. -/
theorem ratSpaceC_ne_ratSpaceOrder : ratSpaceC ≠ ratSpaceOrder :=
  ne_of_autGroupSpace_ne (by
    rw [autGroupSpace_ratSpaceC, autGroupSpace_ratSpaceOrder]
    exact autOrder_rat_ssubset_autC.ne')

/-- `ratSpaceB` and `ratSpaceC` are incomparable in the definability-space lattice. -/
theorem ratSpaceB_incomparable_ratSpaceC :
    ¬ (ratSpaceB ≤ ratSpaceC) ∧ ¬ (ratSpaceC ≤ ratSpaceB) := by
  let _ := FirstOrder.Language.strictOrderStructure ℚ
  constructor
  · intro h
    have ha := DefinabilitySpace.autGroupSpace_anti h
    rw [autGroupSpace_ratSpaceB, autGroupSpace_ratSpaceC] at ha
    exact cycCutPerm_notMem_autB (ha cycCutPerm_mem_autC)
  · intro h
    have ha := DefinabilitySpace.autGroupSpace_anti h
    rw [autGroupSpace_ratSpaceB, autGroupSpace_ratSpaceC] at ha
    exact negRatPerm_notMem_autC (ha negRatPerm_mem_autB)

/-- The automorphism group of `ratSpaceB ⊔ ratSpaceC` coincides with `autOrder ℚ`. -/
theorem autGroupSpace_ratSpaceB_sup_ratSpaceC :
    @DefinabilitySpace.autGroupSpace FirstOrder.Language.strictOrder ℚ
        (FirstOrder.Language.strictOrderStructure ℚ) (ratSpaceB ⊔ ratSpaceC) =
      autOrder ℚ := by
  let _ := FirstOrder.Language.strictOrderStructure ℚ
  rw [DefinabilitySpace.autGroupSpace_sup, autGroupSpace_ratSpaceB, autGroupSpace_ratSpaceC]
  exact autB_rat_inf_autC_rat

end SeparationAndDistinctness

/-! ### 3. Cut Characterizations (`autC ℚ` and Proposition 4 for `autS ℚ`) -/

section CutCharacterizations

/-- A rational section (Dedekind cut without completeness): a partition of `ℚ` into two
order-separated pieces `I₁ < I₂` (either piece may be empty). -/
def IsRatCut (I₁ I₂ : Set ℚ) : Prop :=
  I₁ ∪ I₂ = Set.univ ∧ ∀ a ∈ I₁, ∀ b ∈ I₂, a < b

/-- Unfolding characterization of `IsRatCut`. -/
@[simp] theorem isRatCut_iff {I₁ I₂ : Set ℚ} :
    IsRatCut I₁ I₂ ↔ I₁ ∪ I₂ = Set.univ ∧ ∀ a ∈ I₁, ∀ b ∈ I₂, a < b := Iff.rfl

/-- Characterization of `autC ℚ` by increasing maps reversing a rational cut. -/
theorem mem_autC_rat_iff {h : Equiv.Perm ℚ} :
    h ∈ autC ℚ ↔
      ∃ I₁ I₂ : Set ℚ, IsRatCut I₁ I₂ ∧ StrictMonoOn h I₁ ∧ StrictMonoOn h I₂ ∧
        ∀ a ∈ I₁, ∀ b ∈ I₂, h b < h a := by
  constructor
  · intro hc
    by_cases hsm : StrictMono h
    · refine ⟨Set.univ, ∅, ⟨Set.univ_union _, fun _ _ _ hb ↦ hb.elim⟩,
        fun _ _ _ _ hab ↦ hsm hab, fun _ ha ↦ ha.elim, fun _ _ _ hb ↦ hb.elim⟩
    · have hex : ∃ u v : ℚ, u < v ∧ h v < h u := by
        by_contra hnone
        push Not at hnone
        apply hsm
        intro u v huv
        exact lt_of_le_of_ne (hnone u v huv) (h.injective.ne huv.ne)
      obtain ⟨u, v, huv, hvu⟩ := hex
      let I₁ : Set ℚ := { x : ℚ | x ≤ u ∨ (u < x ∧ h u < h x) }
      let I₂ : Set ℚ := { x : ℚ | v ≤ x ∨ (x < v ∧ h x < h v) }
      have hcut_u : ∀ x : ℚ, x ∈ I₁ ∨ x ∈ I₂ := by
        intro x
        by_cases hx1 : x ≤ u
        · exact Or.inl (Or.inl hx1)
        · by_cases hx2 : v ≤ x
          · exact Or.inr (Or.inl hx2)
          · push Not at hx1 hx2
            have hcx := (mem_autC_iff.mp hc u x v).mpr
              (cycleRel_iff.mpr (Or.inl ⟨hx1, hx2⟩))
            rcases cycleRel_iff.mp hcx with ⟨hux, hxv⟩ | ⟨hxv, _⟩ | ⟨_, hux⟩
            · linarith
            · exact Or.inr (Or.inr ⟨hx2, hxv⟩)
            · exact Or.inl (Or.inr ⟨hx1, hux⟩)
      have ha_lt_v : ∀ a ∈ I₁, a < v := by
        intro a ha
        rcases ha with hau | ⟨hua, hhu⟩
        · exact hau.trans_lt huv
        · by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hva
          · exact absurd (hvu.trans hhu) (lt_irrefl _)
          · have hca := (mem_autC_iff.mp hc u v a).mpr
              (cycleRel_iff.mpr (Or.inl ⟨huv, hva⟩))
            rcases cycleRel_iff.mp hca with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hu_lt_b : ∀ b ∈ I₂, u < b := by
        intro b hb
        rcases hb with hvb | ⟨hbv, hhb⟩
        · exact huv.trans_le hvb
        · by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hbu
          · exact absurd (hhb.trans hvu) (lt_irrefl _)
          · have hcb := (mem_autC_iff.mp hc b u v).mpr
              (cycleRel_iff.mpr (Or.inl ⟨hbu, huv⟩))
            rcases cycleRel_iff.mp hcb with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have ha_lt_b : ∀ a ∈ I₁, ∀ b ∈ I₂, a < b := by
        intro a ha b hb
        rcases ha with hau | ⟨hua, hhu⟩
        · exact hau.trans_lt (hu_lt_b b hb)
        · rcases hb with hvb | ⟨hbv, hhb⟩
          · exact (ha_lt_v a (Or.inr ⟨hua, hhu⟩)).trans_le hvb
          · by_contra hba
            push Not at hba
            rcases eq_or_lt_of_le hba with rfl | hltba
            · linarith
            · have hcb := (mem_autC_iff.mp hc u b a).mpr
                (cycleRel_iff.mpr (Or.inl ⟨hu_lt_b b (Or.inr ⟨hbv, hhb⟩), hltba⟩))
              rcases cycleRel_iff.mp hcb with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hva : ∀ a ∈ I₁, h v < h a := by
        intro a ha
        rcases ha with hau | ⟨_, hhu⟩
        · rcases eq_or_lt_of_le hau with rfl | hau'
          · exact hvu
          · have hca := (mem_autC_iff.mp hc a u v).mpr
              (cycleRel_iff.mpr (Or.inl ⟨hau', huv⟩))
            rcases cycleRel_iff.mp hca with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        · exact hvu.trans hhu
      have hbu : ∀ b ∈ I₂, h b < h u := by
        intro b hb
        rcases hb with hvb | ⟨_, hhb⟩
        · rcases eq_or_lt_of_le hvb with rfl | hvb'
          · exact hvu
          · have hcb := (mem_autC_iff.mp hc u v b).mpr
              (cycleRel_iff.mpr (Or.inl ⟨huv, hvb'⟩))
            rcases cycleRel_iff.mp hcb with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        · exact hhb.trans hvu
      have hba : ∀ a ∈ I₁, ∀ b ∈ I₂, h b < h a := by
        intro a ha b hb
        rcases ha with hau | ⟨_, hhu⟩
        · rcases hb with hvb | ⟨_, hhb⟩
          · rcases eq_or_lt_of_le hau with rfl | hau'
            · exact hbu b (Or.inl hvb)
            · rcases eq_or_lt_of_le hvb with rfl | hvb'
              · exact hva a (Or.inl hau)
              · have hcab := (mem_autC_iff.mp hc a u b).mpr
                  (cycleRel_iff.mpr (Or.inl ⟨hau', huv.trans hvb'⟩))
                have hbu' : h b < h u := hbu b (Or.inl hvb)
                rcases cycleRel_iff.mp hcab with ⟨_, _⟩ | ⟨_, _⟩ | ⟨hba', _⟩ <;> linarith
          · exact hhb.trans (hva a (Or.inl hau))
        · exact (hbu b hb).trans hhu
      refine ⟨I₁, I₂, ⟨Set.eq_univ_iff_forall.mpr hcut_u, ha_lt_b⟩, ?_, ?_, hba⟩
      · intro a₁ ha₁ a₂ ha₂ ha₁₂
        have hc12 := (mem_autC_iff.mp hc a₁ a₂ v).mpr
          (cycleRel_iff.mpr (Or.inl ⟨ha₁₂, ha_lt_v a₂ ha₂⟩))
        have h1 := hva a₁ ha₁
        have h2 := hva a₂ ha₂
        rcases cycleRel_iff.mp hc12 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · intro b₁ hb₁ b₂ hb₂ hb₁₂
        have hc12 := (mem_autC_iff.mp hc u b₁ b₂).mpr
          (cycleRel_iff.mpr (Or.inl ⟨hu_lt_b b₁ hb₁, hb₁₂⟩))
        have h1 := hbu b₁ hb₁
        have h2 := hbu b₂ hb₂
        rcases cycleRel_iff.mp hc12 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rintro ⟨I₁, I₂, ⟨huniv, hlt⟩, hsm₁, hsm₂, hrev⟩
    refine autC_of_fwd ?_
    have hmem : ∀ q : ℚ, q ∈ I₁ ∨ q ∈ I₂ := fun q ↦ by
      have : q ∈ I₁ ∪ I₂ := huniv.symm ▸ Set.mem_univ q
      exact this
    have step : ∀ a b c : ℚ, a < b → b < c → cycleRel (h a) (h b) (h c) := by
      intro a b c hab hbc
      rcases hmem a with ha | ha <;> rcases hmem b with hb | hb <;> rcases hmem c with hc | hc
      · exact cycleRel_iff.mpr (Or.inl ⟨hsm₁ ha hb hab, hsm₁ hb hc hbc⟩)
      · exact cycleRel_iff.mpr (Or.inr (Or.inr ⟨hrev a ha c hc, hsm₁ ha hb hab⟩))
      · exact absurd (hlt c hc b hb) hbc.asymm
      · exact cycleRel_iff.mpr (Or.inr (Or.inl ⟨hsm₂ hb hc hbc, hrev a ha c hc⟩))
      · exact absurd (hlt b hb a ha) hab.asymm
      · exact absurd (hlt b hb a ha) hab.asymm
      · exact absurd (hlt c hc a ha) (hab.trans hbc).asymm
      · exact cycleRel_iff.mpr (Or.inl ⟨hsm₂ ha hb hab, hsm₂ hb hc hbc⟩)
    intro a b c hc
    rcases cycleRel_iff.mp hc with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
    · exact step a b c hab hbc
    · exact cycleRel_rot.mpr (step b c a hbc hca)
    · exact cycleRel_rot.mp (step c a b hca hab)

private lemma autC_of_autS_of_cycle {f : Equiv.Perm ℚ} (hf : f ∈ autS ℚ)
    (hc012 : cycleRel (f 0) (f 1) (f 2)) : f ∈ autC ℚ := by
  have hstep : ∀ p q r x : ℚ,
      cycleRel p q r → cycleRel p r x → cycleRel (f p) (f q) (f r) →
      cycleRel (f q) (f r) (f x) := by
    intro p q r x hpqr hprx hfpqr
    have hs : sepRel p q r x := sepRel_iff_cycleRel.mpr (Or.inl ⟨hpqr, hprx⟩)
    have hfs : sepRel (f p) (f q) (f r) (f x) := (mem_autS_iff.mp hf p q r x).mpr hs
    have hfprx : cycleRel (f p) (f r) (f x) := by
      rcases sepRel_iff_cycleRel.mp hfs with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exfalso
        rcases cycleRel_iff.mp hfpqr with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ <;>
          rcases cycleRel_iff.mp h2 with ⟨w, z⟩ | ⟨w, z⟩ | ⟨w, z⟩ <;>
          linarith
    rcases cycleRel_iff.mp hfpqr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases cycleRel_iff.mp hfprx with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact cycleRel_iff.mpr (Or.inl ⟨h2, h4⟩)
    · exfalso; linarith
    · exact cycleRel_iff.mpr (Or.inr (Or.inr ⟨h3.trans h1, h2⟩))
    · exfalso; linarith
    · exact cycleRel_iff.mpr (Or.inl ⟨h1, h3⟩)
    · exfalso; linarith
    · exfalso; linarith
    · exact cycleRel_iff.mpr (Or.inr (Or.inl ⟨h3, h4.trans h2⟩))
    · exfalso; linarith
  refine autC_of_fwd ?_
  have hsorted : ∀ a b c : ℚ, a < b → b < c → cycleRel (f a) (f b) (f c) := by
    intro a b c hab hbc
    let M : ℚ := max 2 c + 1
    let d : ℚ := M + 1
    let e : ℚ := M + 2
    let g : ℚ := M + 3
    have h2M : 2 < M := by dsimp [M]; linarith [le_max_left (2 : ℚ) c]
    have hcM : c < M := by dsimp [M]; linarith [le_max_right (2 : ℚ) c]
    have h2d : 2 < d := by dsimp [d]; linarith
    have hde : d < e := by dsimp [d, e]; linarith
    have heg : e < g := by dsimp [e, g]; linarith
    have hcd : c < d := hcM.trans (by dsimp [d]; linarith)
    have hce : c < e := hcd.trans hde
    have hcg : c < g := hce.trans heg
    have hbd : b < d := hbc.trans hcd
    have hbe : b < e := hbc.trans hce
    have hbg : b < g := hbc.trans hcg
    have had : a < d := hab.trans hbd
    have hae : a < e := hab.trans hbe
    have h12d : cycleRel (f 1) (f 2) (f d) :=
      hstep 0 1 2 d (cycleRel_iff.mpr (Or.inl ⟨zero_lt_one, one_lt_two⟩))
        (cycleRel_iff.mpr (Or.inl ⟨by norm_num, h2d⟩)) hc012
    have h2de : cycleRel (f 2) (f d) (f e) :=
      hstep 1 2 d e (cycleRel_iff.mpr (Or.inl ⟨one_lt_two, h2d⟩))
        (cycleRel_iff.mpr (Or.inl ⟨one_lt_two.trans h2d, hde⟩)) h12d
    have hdeg : cycleRel (f d) (f e) (f g) :=
      hstep 2 d e g (cycleRel_iff.mpr (Or.inl ⟨h2d, hde⟩))
        (cycleRel_iff.mpr (Or.inl ⟨h2d.trans hde, heg⟩)) h2de
    have hega : cycleRel (f e) (f g) (f a) :=
      hstep d e g a (cycleRel_iff.mpr (Or.inl ⟨hde, heg⟩))
        (cycleRel_iff.mpr (Or.inr (Or.inr ⟨had, hde.trans heg⟩))) hdeg
    have hgab : cycleRel (f g) (f a) (f b) :=
      hstep e g a b (cycleRel_iff.mpr (Or.inr (Or.inr ⟨hae, heg⟩)))
        (cycleRel_iff.mpr (Or.inr (Or.inl ⟨hab, hbe⟩))) hega
    exact hstep g a b c (cycleRel_iff.mpr (Or.inr (Or.inl ⟨hab, hbg⟩)))
      (cycleRel_iff.mpr (Or.inr (Or.inl ⟨hbc, hcg⟩))) hgab
  intro a b c hc
  rcases cycleRel_iff.mp hc with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
  · exact hsorted a b c hab hbc
  · exact cycleRel_rot.mpr (hsorted b c a hbc hca)
  · exact cycleRel_rot.mp (hsorted c a b hca hab)

/-- A permutation preserves separation `S` on `ℚ` iff either it or its negation belongs to
`autC ℚ`. -/
theorem mem_autS_rat_iff_autC_or_neg {h : Equiv.Perm ℚ} :
    h ∈ autS ℚ ↔ h ∈ autC ℚ ∨ (Equiv.neg ℚ * h) ∈ autC ℚ := by
  constructor
  · intro hs
    have hne01 : h 0 ≠ h 1 := h.injective.ne (by norm_num)
    have hne12 : h 1 ≠ h 2 := h.injective.ne (by norm_num)
    have hne20 : h 2 ≠ h 0 := h.injective.ne (by norm_num)
    have hneg_mem : Equiv.neg ℚ * h ∈ autS ℚ := (autS ℚ).mul_mem negRatPerm_mem_autS hs
    have hneg0 : (Equiv.neg ℚ * h) 0 = -(h 0) := rfl
    have hneg1 : (Equiv.neg ℚ * h) 1 = -(h 1) := rfl
    have hneg2 : (Equiv.neg ℚ * h) 2 = -(h 2) := rfl
    rcases lt_or_gt_of_ne hne01 with h01 | h10 <;>
      rcases lt_or_gt_of_ne hne12 with h12 | h21 <;>
      rcases lt_or_gt_of_ne hne20 with h20 | h02
    · exact absurd (h01.trans (h12.trans h20)) (lt_irrefl _)
    · exact Or.inl (autC_of_autS_of_cycle hs (cycleRel_iff.mpr (Or.inl ⟨h01, h12⟩)))
    · exact Or.inl (autC_of_autS_of_cycle hs (cycleRel_iff.mpr (Or.inr (Or.inr ⟨h20, h01⟩))))
    · exact Or.inr (autC_of_autS_of_cycle hneg_mem (cycleRel_iff.mpr
        (Or.inr (Or.inl ⟨by rw [hneg1, hneg2]; exact neg_lt_neg h21,
          by rw [hneg2, hneg0]; exact neg_lt_neg h02⟩))))
    · exact Or.inl (autC_of_autS_of_cycle hs (cycleRel_iff.mpr (Or.inr (Or.inl ⟨h12, h20⟩))))
    · exact Or.inr (autC_of_autS_of_cycle hneg_mem (cycleRel_iff.mpr
        (Or.inr (Or.inr ⟨by rw [hneg2, hneg0]; exact neg_lt_neg h02,
          by rw [hneg0, hneg1]; exact neg_lt_neg h10⟩))))
    · exact Or.inr (autC_of_autS_of_cycle hneg_mem (cycleRel_iff.mpr
        (Or.inl ⟨by rw [hneg0, hneg1]; exact neg_lt_neg h10,
          by rw [hneg1, hneg2]; exact neg_lt_neg h21⟩)))
    · exact absurd (h02.trans (h21.trans h10)) (lt_irrefl _)
  · rintro (hc | hnc)
    · exact autC_rat_le_autS hc
    · have hs : Equiv.neg ℚ * h ∈ autS ℚ := autC_rat_le_autS hnc
      have heq : h = Equiv.neg ℚ * (Equiv.neg ℚ * h) := by ext q; simp
      rw [heq]
      exact (autS ℚ).mul_mem negRatPerm_mem_autS hs

private lemma not_ratCut_anti_and_mono (h : Equiv.Perm ℚ) :
    ¬ ((∃ I₁ I₂ : Set ℚ, IsRatCut I₁ I₂ ∧ StrictAntiOn h I₁ ∧ StrictAntiOn h I₂ ∧
        ∀ a ∈ I₁, ∀ b ∈ I₂, h a < h b) ∧
      (∃ J₁ J₂ : Set ℚ, IsRatCut J₁ J₂ ∧ StrictMonoOn h J₁ ∧ StrictMonoOn h J₂ ∧
        ∀ a ∈ J₁, ∀ b ∈ J₂, h b < h a)) := by
  rintro ⟨⟨I₁, I₂, hIcut, hIa₁, hIa₂, _⟩, ⟨J₁, J₂, hJcut, hJm₁, hJm₂, _⟩⟩
  classical
  let f : Fin 5 → Bool × Bool := fun k ↦
    (decide ((k : ℚ) ∈ I₁), decide ((k : ℚ) ∈ J₁))
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hIcov : ∀ q : ℚ, q ∈ I₁ ∨ q ∈ I₂ := fun q ↦ by
    have : q ∈ I₁ ∪ I₂ := hIcut.1.symm ▸ Set.mem_univ q
    exact this
  have hJcov : ∀ q : ℚ, q ∈ J₁ ∨ q ∈ J₂ := fun q ↦ by
    have : q ∈ J₁ ∪ J₂ := hJcut.1.symm ▸ Set.mem_univ q
    exact this
  have hlt_contra : ∀ {u v : Fin 5}, u < v → f u = f v → False := by
    intro u v huv hfuv
    have hltQ : (u : ℚ) < (v : ℚ) := Nat.cast_lt.mpr huv
    have hanti : h (v : ℚ) < h (u : ℚ) := by
      have hIeq : decide ((u : ℚ) ∈ I₁) = decide ((v : ℚ) ∈ I₁) := congrArg Prod.fst hfuv
      by_cases hu : (u : ℚ) ∈ I₁
      · have hv : (v : ℚ) ∈ I₁ := of_decide_eq_true (hIeq.symm.trans (decide_eq_true hu))
        exact hIa₁ hu hv hltQ
      · have hu₂ : (u : ℚ) ∈ I₂ := (hIcov (u : ℚ)).resolve_left hu
        have hv₁ : (v : ℚ) ∉ I₁ := fun hv ↦
          hu (of_decide_eq_true (hIeq.trans (decide_eq_true hv)))
        have hv₂ : (v : ℚ) ∈ I₂ := (hIcov (v : ℚ)).resolve_left hv₁
        exact hIa₂ hu₂ hv₂ hltQ
    have hmono : h (u : ℚ) < h (v : ℚ) := by
      have hJeq : decide ((u : ℚ) ∈ J₁) = decide ((v : ℚ) ∈ J₁) := congrArg Prod.snd hfuv
      by_cases hu : (u : ℚ) ∈ J₁
      · have hv : (v : ℚ) ∈ J₁ := of_decide_eq_true (hJeq.symm.trans (decide_eq_true hu))
        exact hJm₁ hu hv hltQ
      · have hu₂ : (u : ℚ) ∈ J₂ := (hJcov (u : ℚ)).resolve_left hu
        have hv₁ : (v : ℚ) ∉ J₁ := fun hv ↦
          hu (of_decide_eq_true (hJeq.trans (decide_eq_true hv)))
        have hv₂ : (v : ℚ) ∈ J₂ := (hJcov (v : ℚ)).resolve_left hv₁
        exact hJm₂ hu₂ hv₂ hltQ
    exact hanti.asymm hmono
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hlt_contra hlt heq
  · exact absurd rfl hij
  · exact hlt_contra hgt heq.symm

/-- Proposition 4 (`main.tex:481-490`): `h ∈ autS ℚ` if and only if for some rational section
`(I₁, I₂)`, `h` satisfies exactly one of:
(i) `h` decreases on `I₁` and `I₂` while preserving `I₁ < I₂`, or
(ii) `h` increases on `I₁` and `I₂` while reversing `I₁ < I₂`. -/
theorem proposition4 (h : Equiv.Perm ℚ) :
    h ∈ autS ℚ ↔
      Xor
        (∃ I₁ I₂ : Set ℚ, IsRatCut I₁ I₂ ∧ StrictAntiOn h I₁ ∧ StrictAntiOn h I₂ ∧
          ∀ a ∈ I₁, ∀ b ∈ I₂, h a < h b)
        (∃ I₁ I₂ : Set ℚ, IsRatCut I₁ I₂ ∧ StrictMonoOn h I₁ ∧ StrictMonoOn h I₂ ∧
          ∀ a ∈ I₁, ∀ b ∈ I₂, h b < h a) := by
  have hneg : (Equiv.neg ℚ * h) ∈ autC ℚ ↔
      ∃ I₁ I₂ : Set ℚ, IsRatCut I₁ I₂ ∧ StrictAntiOn h I₁ ∧ StrictAntiOn h I₂ ∧
        ∀ a ∈ I₁, ∀ b ∈ I₂, h a < h b := by
    rw [mem_autC_rat_iff]
    refine exists₂_congr fun I₁ I₂ ↦ and_congr_right fun _ ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.neg_apply, StrictMonoOn, StrictAntiOn, neg_lt_neg_iff]
  rw [mem_autS_rat_iff_autC_or_neg, mem_autC_rat_iff, hneg]
  have hdisj := not_ratCut_anti_and_mono h
  constructor
  · rintro (hc | ha)
    · exact Or.inr ⟨hc, fun hanti ↦ hdisj ⟨hanti, hc⟩⟩
    · exact Or.inl ⟨ha, fun hmono ↦ hdisj ⟨ha, hmono⟩⟩
  · rintro (⟨ha, _⟩ | ⟨hc, _⟩)
    · exact Or.inr ha
    · exact Or.inl hc

end CutCharacterizations

/-! ### 4. Rank Permutations and Pattern Subgroups -/

section RankPermutations

private lemma eq_one_of_strictMono_perm {k : ℕ} (q : Equiv.Perm (Fin k))
    (hq : StrictMono q) : q = 1 := by
  have hle : ∀ (σ : Equiv.Perm (Fin k)), StrictMono σ → ∀ (n : ℕ) (hn : n < k),
      n ≤ (σ ⟨n, hn⟩).1 := by
    intro σ hσ n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_contra hlt
      push Not at hlt
      have h1 : (σ ⟨n, hn⟩).1 ≤ (σ (σ ⟨n, hn⟩)).1 := by
        simpa only [Fin.eta] using ih (σ ⟨n, hn⟩).1 hlt (σ ⟨n, hn⟩).2
      have h2 : (σ (σ ⟨n, hn⟩)).1 < (σ ⟨n, hn⟩).1 := hσ (Fin.lt_def.mpr hlt)
      omega
  have hsymm : StrictMono q.symm := fun a b hab ↦ by
    by_contra hba
    push Not at hba
    exact (hq.monotone hba).not_gt (by simpa using hab)
  ext i
  exact le_antisymm (by simpa using hle q.symm hsymm (q i).1 (q i).2) (hle q hq i.1 i.2)

/-- The rank permutation in `Equiv.Perm (Fin k)` induced by an injective tuple `f : Fin k → ℚ`:
`rankPerm f hf i` is the `0`-indexed rank of `f i` in the ascending sort of `f`. -/
noncomputable def rankPerm {k : ℕ} (f : Fin k → ℚ) (hf : Function.Injective f) :
    Equiv.Perm (Fin k) :=
  let s : Finset ℚ := Finset.univ.image f
  have hs : s.card = k :=
    (Finset.card_image_of_injective Finset.univ hf).trans (Finset.card_fin k)
  let iso : Fin k ≃o s := s.orderIsoOfFin hs
  let toFun : Fin k → Fin k := fun i ↦
    iso.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hinj : Function.Injective toFun := fun i j hij ↦ by
    have hval : (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : s) =
        ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩ := iso.symm.injective hij
    exact hf (congrArg Subtype.val hval)
  Equiv.ofBijective toFun ((Finite.injective_iff_bijective).mp hinj)

/-- `rankPerm f hf` preserves the strict order of values of `f`. -/
theorem rankPerm_lt_iff_lt {k : ℕ} {f : Fin k → ℚ} (hf : Function.Injective f)
    (i j : Fin k) :
    rankPerm f hf i < rankPerm f hf j ↔ f i < f j := by
  let s : Finset ℚ := Finset.univ.image f
  have hs : s.card = k :=
    (Finset.card_image_of_injective Finset.univ hf).trans (Finset.card_fin k)
  let iso : Fin k ≃o s := s.orderIsoOfFin hs
  change iso.symm ⟨f i, _⟩ < iso.symm ⟨f j, _⟩ ↔ f i < f j
  rw [iso.symm.lt_iff_lt]
  exact Iff.rfl

/-- Uniqueness of `rankPerm`: any permutation of `Fin k` inducing the same strict order as `f`
coincides with `rankPerm f hf`. -/
theorem rankPerm_eq_of_lt_iff_lt {k : ℕ} {f : Fin k → ℚ} (hf : Function.Injective f)
    {π : Equiv.Perm (Fin k)} (hπ : ∀ i j : Fin k, π i < π j ↔ f i < f j) :
    rankPerm f hf = π := by
  have hsm : StrictMono (rankPerm f hf * π⁻¹) := by
    intro u v huv
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rankPerm_lt_iff_lt, ← hπ]
    simpa using huv
  exact mul_inv_eq_one.mp (eq_one_of_strictMono_perm (rankPerm f hf * π⁻¹) hsm)

/-- Conjugating `rankPerm f hf` by `Fin.revPerm` gives the rank permutation of
`i ↦ -f (Fin.revPerm i)`. -/
theorem rankPerm_neg_rev {k : ℕ} {f : Fin k → ℚ} (hf : Function.Injective f)
    (hf' : Function.Injective (fun i ↦ -f (Fin.revPerm i))) :
    rankPerm (fun i ↦ -f (Fin.revPerm i)) hf' =
      Fin.revPerm * rankPerm f hf * Fin.revPerm := by
  refine rankPerm_eq_of_lt_iff_lt hf' fun i j ↦ ?_
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
    rankPerm_lt_iff_lt, neg_lt_neg_iff]

/-- The subgroup of `Equiv.Perm (Fin k)` consisting of order-pattern permutations realized by
elements of `G` on strictly increasing `k`-tuples in `ℚ`. -/
def patternSubgroup (G : Subgroup (Equiv.Perm ℚ)) (k : ℕ) :
    Subgroup (Equiv.Perm (Fin k)) where
  carrier := { π | ∀ a : Fin k → ℚ, StrictMono a →
    ∃ g ∈ G, ∀ i j : Fin k, π i < π j ↔ g (a i) < g (a j) }
  one_mem' a ha := ⟨1, G.one_mem, fun _ _ ↦ by simpa using ha.lt_iff_lt.symm⟩
  mul_mem' {σ π} hσ hπ a ha := by
    obtain ⟨g₁, hg₁, hord₁⟩ := hπ a ha
    let b : Fin k → ℚ := fun u ↦ g₁ (a (π⁻¹ u))
    have hb : StrictMono b := fun u v huv ↦ by
      change g₁ (a (π⁻¹ u)) < g₁ (a (π⁻¹ v))
      rw [← hord₁]
      simpa using huv
    obtain ⟨g₂, hg₂, hord₂⟩ := hσ b hb
    refine ⟨g₂ * g₁, G.mul_mem hg₂ hg₁, fun i j ↦ ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hord₂ (π i) (π j)]
    simp [b]
  inv_mem' {π} hπ := by
    have hmul_aux : ∀ {σ τ : Equiv.Perm (Fin k)},
        (∀ a : Fin k → ℚ, StrictMono a →
          ∃ g ∈ G, ∀ i j : Fin k, σ i < σ j ↔ g (a i) < g (a j)) →
        (∀ a : Fin k → ℚ, StrictMono a →
          ∃ g ∈ G, ∀ i j : Fin k, τ i < τ j ↔ g (a i) < g (a j)) →
        ∀ a : Fin k → ℚ, StrictMono a →
          ∃ g ∈ G, ∀ i j : Fin k, (σ * τ) i < (σ * τ) j ↔ g (a i) < g (a j) := by
      intro σ τ hσ hτ a ha
      obtain ⟨g₁, hg₁, hord₁⟩ := hτ a ha
      let b : Fin k → ℚ := fun u ↦ g₁ (a (τ⁻¹ u))
      have hb : StrictMono b := fun u v huv ↦ by
        change g₁ (a (τ⁻¹ u)) < g₁ (a (τ⁻¹ v))
        rw [← hord₁]
        simpa using huv
      obtain ⟨g₂, hg₂, hord₂⟩ := hσ b hb
      refine ⟨g₂ * g₁, G.mul_mem hg₂ hg₁, fun i j ↦ ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hord₂ (τ i) (τ j)]
      simp [b]
    let N := Fintype.card (Fin k → Fin k)
    have hcard : Fintype.card (Fin k → Fin k) < Fintype.card (Fin (N + 1)) := by simp [N]
    obtain ⟨a, b, hab, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N + 1) ↦ ⇑(π ^ i.1)) hcard
    have heq' : π ^ a.1 = π ^ b.1 := DFunLike.coe_injective heq
    have hpow_ex : ∃ n : ℕ, 0 < n ∧ π ^ n = 1 := by
      rcases lt_trichotomy a.1 b.1 with hlt | heq_val | hgt
      · refine ⟨b.1 - a.1, Nat.sub_pos_of_lt hlt, ?_⟩
        have hmul : π ^ a.1 * π ^ (b.1 - a.1) = π ^ a.1 * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
          exact heq'.symm
        exact mul_left_cancel hmul
      · exact absurd (Fin.ext heq_val) hab
      · refine ⟨a.1 - b.1, Nat.sub_pos_of_lt hgt, ?_⟩
        have hmul : π ^ b.1 * π ^ (a.1 - b.1) = π ^ b.1 * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one]
          exact heq'
        exact mul_left_cancel hmul
    obtain ⟨n, hn, hpow⟩ := hpow_ex
    have hinv : π⁻¹ = π ^ (n - 1) := by
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      have hmul : π * π ^ (n - 1) = 1 := by rw [← pow_succ', hn1, hpow]
      exact mul_eq_one_iff_inv_eq.mp hmul
    rw [hinv]
    clear hinv hpow hcard a b hab heq heq'
    induction n - 1 with
    | zero =>
      rw [pow_zero]
      intro a ha
      exact ⟨1, G.one_mem, fun _ _ ↦ by simpa using ha.lt_iff_lt.symm⟩
    | succ m ih =>
      rw [pow_succ]
      exact hmul_aux ih hπ

/-- Membership characterization for `patternSubgroup G k`. -/
@[simp] theorem mem_patternSubgroup_iff {G : Subgroup (Equiv.Perm ℚ)} {k : ℕ}
    {π : Equiv.Perm (Fin k)} :
    π ∈ patternSubgroup G k ↔
      ∀ a : Fin k → ℚ, StrictMono a →
        ∃ g ∈ G, ∀ i j : Fin k, π i < π j ↔ g (a i) < g (a j) := Iff.rfl

/-- Under `autOrder ℚ ≤ G`, realizing a pattern on one strictly increasing `k`-tuple suffices
for membership in `patternSubgroup G k`. -/
theorem mem_patternSubgroup_iff_exists {G : Subgroup (Equiv.Perm ℚ)} (hO : autOrder ℚ ≤ G)
    {k : ℕ} {π : Equiv.Perm (Fin k)} :
    π ∈ patternSubgroup G k ↔
      ∃ a : Fin k → ℚ, StrictMono a ∧
        ∃ g ∈ G, ∀ i j : Fin k, π i < π j ↔ g (a i) < g (a j) := by
  constructor
  · intro hπ
    refine ⟨fun i ↦ (i : ℚ), fun _ _ hij ↦ Nat.cast_lt.mpr hij, ?_⟩
    exact hπ _ fun _ _ hij ↦ Nat.cast_lt.mpr hij
  · rintro ⟨a₀, ha₀, g₀, hg₀, hord⟩ a ha
    obtain ⟨h, hh, hmap⟩ := exists_autOrder_rat_map ha ha₀
    refine ⟨g₀ * h, G.mul_mem hg₀ (hO hh), fun i j ↦ ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hmap i, hmap j]
    exact hord i j

/-- Under `autOrder ℚ ≤ G`, the rank permutation of `g ∘ a` belongs to `patternSubgroup G k`
whenever `g ∈ G` and `a` is strictly increasing. -/
theorem rankPerm_mem_patternSubgroup {G : Subgroup (Equiv.Perm ℚ)}
    (hO : autOrder ℚ ≤ G) {k : ℕ} {a : Fin k → ℚ} (ha : StrictMono a)
    {g : Equiv.Perm ℚ} (hg : g ∈ G) :
    rankPerm (g ∘ a) (g.injective.comp ha.injective) ∈ patternSubgroup G k := by
  rw [mem_patternSubgroup_iff_exists hO]
  refine ⟨a, ha, g, hg, fun i j ↦ ?_⟩
  exact rankPerm_lt_iff_lt (g.injective.comp ha.injective) i j

/-- Under `autOrder ℚ ≤ G`, any `g₁ ∈ G` agreeing in order with `f` on a strictly increasing
tuple `a` can be adjusted by an element of `autOrder ℚ` to match `f` pointwise on `a`. -/
theorem exists_mem_of_same_order {G : Subgroup (Equiv.Perm ℚ)} (hO : autOrder ℚ ≤ G)
    {k : ℕ} {a : Fin k → ℚ} {f : Fin k → ℚ} (hf : Function.Injective f)
    {g₁ : Equiv.Perm ℚ} (hg₁ : g₁ ∈ G)
    (hord : ∀ i j : Fin k, g₁ (a i) < g₁ (a j) ↔ f i < f j) :
    ∃ g ∈ G, ∀ i : Fin k, g (a i) = f i := by
  let π := rankPerm f hf
  let u : Fin k → ℚ := fun r ↦ g₁ (a (π⁻¹ r))
  let v : Fin k → ℚ := fun r ↦ f (π⁻¹ r)
  have hu : StrictMono u := fun r s hrs ↦ by
    change g₁ (a (π⁻¹ r)) < g₁ (a (π⁻¹ s))
    rw [hord, ← rankPerm_lt_iff_lt hf]
    simpa [π] using hrs
  have hv : StrictMono v := fun r s hrs ↦ by
    change f (π⁻¹ r) < f (π⁻¹ s)
    rw [← rankPerm_lt_iff_lt hf]
    simpa [π] using hrs
  obtain ⟨g₂, hg₂, hmap⟩ := exists_autOrder_rat_map hu hv
  refine ⟨g₂ * g₁, G.mul_mem (hO hg₂) hg₁, fun i ↦ ?_⟩
  have h := hmap (π i)
  simpa [u, v] using h

/-- If the order pattern of `σ` on the sorted enumeration of `F : Finset ℚ` lies in
`patternSubgroup G F.card`, then some `g ∈ G` agrees with `σ` on `F`. -/
theorem eqOn_finset_of_patternSubgroup {G : Subgroup (Equiv.Perm ℚ)} (hO : autOrder ℚ ≤ G)
    {σ : Equiv.Perm ℚ} {F : Finset ℚ}
    (hπ : rankPerm (σ ∘ F.orderEmbOfFin rfl)
      (σ.injective.comp (F.orderEmbOfFin rfl).strictMono.injective) ∈
      patternSubgroup G F.card) :
    ∃ g ∈ G, Set.EqOn g σ F := by
  let a : Fin F.card → ℚ := F.orderEmbOfFin rfl
  have ha : StrictMono a := (F.orderEmbOfFin rfl).strictMono
  have hf : Function.Injective (σ ∘ a) := σ.injective.comp ha.injective
  obtain ⟨g₁, hg₁, hord⟩ := hπ a ha
  have hord' : ∀ i j : Fin F.card, g₁ (a i) < g₁ (a j) ↔ (σ ∘ a) i < (σ ∘ a) j := fun i j ↦ by
    rw [← hord i j, rankPerm_lt_iff_lt hf]
  obtain ⟨g, hg, hmap⟩ := exists_mem_of_same_order hO hf hg₁ hord'
  refine ⟨g, hg, fun q hq ↦ ?_⟩
  have hmem : q ∈ Set.range a := by
    change q ∈ Set.range (F.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact hq
  obtain ⟨i, rfl⟩ := hmem
  exact hmap i

/-- If `G` is pointwise closed, contains `autOrder ℚ`, and realizes every finite pattern, then
`G = ⊤`. -/
theorem eq_top_of_forall_patternSubgroup_eq_top {G : Subgroup (Equiv.Perm ℚ)}
    (hG : IsPointwiseClosed G) (hO : autOrder ℚ ≤ G)
    (hpat : ∀ k : ℕ, patternSubgroup G k = ⊤) :
    G = ⊤ := by
  refine eq_top_iff.mpr fun σ _ ↦ ?_
  rw [isPointwiseClosed_iff_forall_finset] at hG
  refine hG σ fun F ↦ eqOn_finset_of_patternSubgroup hO ?_
  rw [hpat F.card]
  exact Subgroup.mem_top _

/-- If `patternSubgroup G 2 = ⊥`, then `G = autOrder ℚ`. -/
theorem eq_autOrder_of_patternSubgroup_two_eq_bot {G : Subgroup (Equiv.Perm ℚ)}
    (hO : autOrder ℚ ≤ G) (h2 : patternSubgroup G 2 = ⊥) :
    G = autOrder ℚ := by
  refine le_antisymm ?_ hO
  intro g hg
  rw [mem_autOrder_iff]
  intro x y hxy
  let a : Fin 2 → ℚ := ![x, y]
  have ha : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hmem := rankPerm_mem_patternSubgroup hO ha hg
  rw [h2, Subgroup.mem_bot] at hmem
  have h01 := rankPerm_lt_iff_lt (g.injective.comp ha.injective) 0 1
  rw [hmem] at h01
  exact h01.mp zero_lt_one

/-- If `autOrder ℚ ≤ G` and `G ≠ autOrder ℚ`, then `patternSubgroup G 2 = ⊤`. -/
theorem patternSubgroup_two_eq_top_of_ne {G : Subgroup (Equiv.Perm ℚ)}
    (hO : autOrder ℚ ≤ G) (hne : G ≠ autOrder ℚ) :
    patternSubgroup G 2 = ⊤ := by
  have hex : ∃ g ∈ G, g ∉ autOrder ℚ := by
    by_contra hnone; push Not at hnone; exact hne (le_antisymm hnone hO)
  obtain ⟨g, hg, hgno⟩ := hex
  rw [mem_autOrder_iff] at hgno; push Not at hgno
  obtain ⟨x, y, hxy, hle⟩ := hgno
  have hyx : g y < g x := lt_of_le_of_ne hle (g.injective.ne hxy.ne')
  let a : Fin 2 → ℚ := ![x, y]
  have ha : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hsw : Equiv.swap (0 : Fin 2) 1 ∈ patternSubgroup G 2 := by
    rw [mem_patternSubgroup_iff_exists hO]
    refine ⟨a, ha, g, hg, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [a, hyx, hyx.not_gt]
  refine eq_top_iff.mpr fun π _ ↦ ?_
  match h0 : π 0, h1 : π 1 with
  | 0, 0 | 1, 1 => exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  | 0, 1 =>
    have heq : π = 1 := by ext i; fin_cases i <;> simp [h0, h1]
    exact heq ▸ (patternSubgroup G 2).one_mem
  | 1, 0 =>
    have heq : π = Equiv.swap 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
    exact heq ▸ hsw

end RankPermutations

end Papers.arxiv_2411_18181
