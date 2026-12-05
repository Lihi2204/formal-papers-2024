module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi--Qiang Chen, Yuchen Ding, "On a problem
   of Nathanson on non-minimal additive complements", arXiv:2407.04388,
   https://arxiv.org/abs/2407.04388. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.MinimalComplement.Periodic
public import Papers.arxiv_2407_04388.GapCriterion

import Mathlib.Data.Int.Interval

/-!
# Periodic-Structure Non-Minimality Criterion (`arXiv:2407.04388`, Sections 1 and 3)

Formalization of the eventual-periodicity gap bound in Section 1, the general ray-deletion
non-minimality proposition (Section 3, Proposition 1), and its specialization to arithmetic
progression tails $Y^{(1)} = D + mk\mathbb{N}$ (Section 1, Theorem 2, proved in Section 3),
together with a concrete intended-domain witness outside the finite-$Y^{(1)}$ regime of
Kiss–Sándor–Yang.

Notice that the proof of Proposition 1 and Theorem 2 requires neither
$Y^{(0)} \subseteq \mathbb{Z}^-$ nor $(Y^{(1)} \bmod m) \cap X_m = \emptyset$; our statements
therefore strictly generalize the hypotheses of `\eqref{eq-new1}`, while the concrete witness
`theorem2_witness_nonempty_infinite` verifies all hypotheses of `\eqref{eq-new1}` jointly.

## Main declarations

- `Papers.arxiv_2407_04388.limsup_gaps_le_of_isEventuallyPeriodic`: any strictly increasing
  enumeration of an eventually periodic subset of `ℤ` with period `T` has consecutive gaps
  satisfying $\limsup_i (w_{i+1} - w_i) \le T$.
- `Papers.arxiv_2407_04388.empty_or_bddBelow_not_bddAbove_of_add_ray_nonminimal`: any subset
  `S ⊆ ℤ` satisfying the left-ray single-element-deletion condition is either empty or bounded
  below and unbounded above (in particular, always bounded below).
- `Papers.arxiv_2407_04388.chen_ding_proposition1`: if `W = (mℕ + Xm) ∪ Y₀ ∪ (D + mS)` with
  `0 < m`, `Xm, D ⊆ [0, m)`, `Y₀` finite with `Y₀.modResidues m ⊆ Xm`, and `S` satisfies the
  left-ray single-element-deletion property, then `W` admits no minimal additive complement in `ℤ`.
- `Papers.arxiv_2407_04388.add_ray_nonminimal_nat_mul`: for `0 < k`, `kℕ` satisfies the
  left-ray single-element-deletion condition.
- `Papers.arxiv_2407_04388.chen_ding_theorem2`: if `W = (mℕ + Xm) ∪ Y₀ ∪ (D + mkℕ)` with
  `0 < m`, `0 < k`, `Xm, D ⊆ [0, m)`, and `Y₀` finite with `Y₀.modResidues m ⊆ Xm`, then `W`
  admits no minimal additive complement in `ℤ`.
- `Papers.arxiv_2407_04388.theorem2_witness_nonempty_infinite`: concrete intended-domain witness
  `W = (3ℕ + {0}) ∪ {-3} ∪ ({1} + 6ℕ)` with negative nonempty `Y₀`, disjoint residue classes,
  and infinite `Y₁`.

## Source correspondence

All references are to `main.tex` (`arXiv:2407.04388`, submitted
2024-07-05):
- Section 1 (eventual-periodicity gap bound, lines 238–241):
  `Papers.arxiv_2407_04388.limsup_gaps_le_of_isEventuallyPeriodic`.
- Section 3 (`\label{thm2}`, Proposition 1, lines 488–685):
  `Papers.arxiv_2407_04388.empty_or_bddBelow_not_bddAbove_of_add_ray_nonminimal`,
  `Papers.arxiv_2407_04388.chen_ding_proposition1`.
- Section 1 (`\label{newtheorem}`, Theorem 2, lines 290–291) & Section 3 (proof of Theorem 2,
  lines 690–718): `Papers.arxiv_2407_04388.add_ray_nonminimal_nat_mul`,
  `Papers.arxiv_2407_04388.chen_ding_theorem2`,
  `Papers.arxiv_2407_04388.theorem2_witness_nonempty_infinite`.

## Formalization Notes

None.
-/

@[expose] public section

/-- Compatibility alias for `PaperLib.MinimalAddComplement.IsEventuallyPeriodic`. -/
abbrev _root_.Set.IsEventuallyPeriodic (X : Set ℤ) (m : ℕ) : Prop :=
  PaperLib.MinimalAddComplement.IsEventuallyPeriodic m X

/-- Compatibility alias for `PaperLib.MinimalAddComplement.modResidues`. -/
abbrev _root_.Set.modResidues (A : Set ℤ) (m : ℕ) : Set ℤ :=
  PaperLib.MinimalAddComplement.modResidues m A

/-- Compatibility alias for `PaperLib.MinimalAddComplement.eventuallyPeriodicSet`. -/
abbrev _root_.Set.eventuallyPeriodicSet (m : ℕ) (Xm Y₀ Y₁ : Set ℤ) : Set ℤ :=
  PaperLib.MinimalAddComplement.eventuallyPeriodicSet m Xm Y₀ Y₁

namespace Papers.arxiv_2407_04388

open scoped Pointwise

/-! ### 1. Eventual-periodicity gap bound -/

section PeriodicGapBound

/-- If `W : Set ℤ` is eventually periodic with period `T` and `w : ℕ → ℤ` is a strictly increasing
enumeration of `W`, then the consecutive gaps satisfy
`Filter.limsup (fun i ↦ ((w (i + 1) - w i).natAbs : ENat)) Filter.atTop ≤ T`. -/
theorem limsup_gaps_le_of_isEventuallyPeriodic {W : Set ℤ} {w : ℕ → ℤ} {T : ℕ}
    (hw : StrictMono w) (hWr : Set.range w = W) (hper : W.IsEventuallyPeriodic T) :
    Filter.limsup (fun i : ℕ ↦ ((w (i + 1) - w i).natAbs : ENat)) Filter.atTop ≤ T := by
  rcases PaperLib.MinimalAddComplement.isEventuallyPeriodic_iff.mp hper with ⟨hT_pos, N, hN⟩
  have hbound : ∀ i : ℕ, w 0 + (i : ℤ) ≤ w i := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt : w i < w (i + 1) := hw (Nat.lt_succ_self i)
      omega
  refine Filter.limsup_le_of_le (h := ?_)
  refine Filter.eventually_atTop.mpr ⟨(N - w 0).toNat, fun i hi ↦ ?_⟩
  have hwi_ge : N ≤ w i := by
    have hb := hbound i
    omega
  have hwi_mem : w i ∈ W := hWr ▸ Set.mem_range_self i
  have hnext_mem : w i + (T : ℤ) ∈ Set.range w := hWr.symm ▸ hN (w i) hwi_mem hwi_ge
  obtain ⟨j, hj⟩ := hnext_mem
  have hij : i < j := hw.lt_iff_lt.mp (by omega)
  have hle : w (i + 1) ≤ w i + (T : ℤ) := hj ▸ hw.monotone hij
  have hgt : w i < w (i + 1) := hw (Nat.lt_succ_self i)
  have hnat : (w (i + 1) - w i).natAbs ≤ T := by omega
  exact_mod_cast hnat

end PeriodicGapBound

/-! ### 2. Automatic lower-boundedness and periodic ray-deletion criterion -/

section Proposition1

/-- Any subset `S : Set ℤ` with the property that every `G : Set ℤ` whose sumset `G + S` contains
a left ray `Set.Iic nG` satisfies `(G \ {g}) + S = G + S` for all `g ∈ G` is either empty or
bounded below and unbounded above. -/
theorem empty_or_bddBelow_not_bddAbove_of_add_ray_nonminimal {S : Set ℤ}
    (hS : ∀ G : Set ℤ, (∃ nG : ℤ, Set.Iic nG ⊆ G + S) →
      ∀ g ∈ G, (G \ {g}) + S = G + S) :
    S = ∅ ∨ (BddBelow S ∧ ¬ BddAbove S) := by
  by_cases hSne : S.Nonempty
  · right
    have hnot_above : ¬ BddAbove S := by
      intro hba
      let M : ℤ := sSup S
      have hM_mem : M ∈ S := Int.csSup_mem hSne hba
      have hM_ge : ∀ s ∈ S, s ≤ M := fun _ hs ↦ le_csSup hba hs
      let G : Set ℤ := Set.Iic (0 : ℤ)
      have hray : Set.Iic M ⊆ G + S := by
        intro x hx
        have hx_le : x ≤ M := hx
        exact Set.mem_add.mpr ⟨x - M, by change x - M ≤ 0; omega, M, hM_mem, sub_add_cancel x M⟩
      have heq := hS G ⟨M, hray⟩ 0 (by change (0 : ℤ) ≤ 0; exact le_rfl)
      have hM_in : M ∈ (G \ {0}) + S := by
        rw [heq]
        exact Set.mem_add.mpr ⟨0, by change (0 : ℤ) ≤ 0; exact le_rfl, M, hM_mem, zero_add M⟩
      rcases Set.mem_add.mp hM_in with ⟨g', hg', s, hs, hgs⟩
      have hg'_le : g' ≤ 0 := hg'.1
      have hg'_ne : g' ≠ 0 := hg'.2
      have hs_le : s ≤ M := hM_ge s hs
      omega
    refine ⟨?_, hnot_above⟩
    by_contra hnot_below
    obtain ⟨G, hG⟩ :=
      PaperLib.MinimalAddComplement.HasMinimalAddComplement.of_not_bddBelow_not_bddAbove
        hnot_below hnot_above
    rcases PaperLib.MinimalAddComplement.isMinimalAddComplement_iff_forall_diff_singleton.mp hG with
      ⟨hGS, herase⟩
    obtain ⟨g, hg⟩ := hGS.nonempty_left
    have hGS_univ : G + S = Set.univ :=
      (PaperLib.MinimalAddComplement.isAddComplement_def G S).mp hGS
    have hray : Set.Iic (0 : ℤ) ⊆ G + S := by
      rw [hGS_univ]
      exact Set.subset_univ _
    have heq := hS G ⟨0, hray⟩ g hg
    exact herase g hg
      ((PaperLib.MinimalAddComplement.isAddComplement_def (G \ {g}) S).mpr (heq.trans hGS_univ))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hSne)

private lemma emod_eq_of_mem_Ico_modEq {m : ℕ} {r a : ℤ}
    (hr : r ∈ Set.Ico 0 (m : ℤ)) (hmod : r ≡ a [ZMOD m]) :
    a % (m : ℤ) = r := by
  rw [← hmod.eq, Int.emod_eq_of_lt hr.1 hr.2]

private lemma exists_nat_mul_add_eq_of_modEq_le {m : ℕ} {a b : ℤ}
    (hm : 0 < m) (hmod : a ≡ b [ZMOD m]) (hle : b ≤ a) :
    ∃ n : ℕ, (m : ℤ) * n + b = a := by
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  obtain ⟨q, hq⟩ := hmod.symm.dvd
  have hq_nonneg : 0 ≤ q := by
    by_contra hlt
    push Not at hlt
    have hmul : (m : ℤ) * q < 0 := Int.mul_neg_of_pos_of_neg hm_pos hlt
    omega
  refine ⟨q.toNat, ?_⟩
  rw [Int.toNat_of_nonneg hq_nonneg]
  omega

/-- **Chen–Ding periodic non-minimality criterion**: Let
`W = Set.eventuallyPeriodicSet m Xm Y₀ (D + mS)` with `0 < m`, `Xm, D ⊆ [0, m)`, and `Y₀` finite
with `Y₀.modResidues m ⊆ Xm`. If `S : Set ℤ` satisfies the left-ray single-element-deletion
condition (whenever `Set.Iic nG ⊆ G + S`, removing any `g ∈ G` leaves `G + S` unchanged), then
`W` admits no minimal additive complement in `ℤ`. -/
theorem chen_ding_proposition1 {m : ℕ} {Xm Y₀ D S : Set ℤ}
    (hm : 0 < m) (hXm : Xm ⊆ Set.Ico 0 (m : ℤ))
    (hY₀_fin : Y₀.Finite) (hY₀_mod : Y₀.modResidues m ⊆ Xm)
    (hD : D ⊆ Set.Ico 0 (m : ℤ))
    (hS : ∀ G : Set ℤ, (∃ nG : ℤ, Set.Iic nG ⊆ G + S) →
      ∀ g ∈ G, (G \ {g}) + S = G + S) :
    ¬ MinimalComplement.HasMinimalAddComplement
        (Set.eventuallyPeriodicSet m Xm Y₀ (D + (fun s : ℤ ↦ (m : ℤ) * s) '' S)) := by
  let Y₁ : Set ℤ := D + (fun s : ℤ ↦ (m : ℤ) * s) '' S
  let W : Set ℤ := Set.eventuallyPeriodicSet m Xm Y₀ Y₁
  change ¬ MinimalComplement.HasMinimalAddComplement W
  rintro ⟨C, hC⟩
  obtain ⟨hCW, hC_uniq⟩ :=
    PaperLib.MinimalAddComplement.isMinimalAddComplement_iff_exists_unique.mp hC
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hS_bdd : BddBelow S := by
    rcases empty_or_bddBelow_not_bddAbove_of_add_ray_nonminimal hS with rfl | ⟨hSb, -⟩
    · exact bddBelow_empty
    · exact hSb
  have hY₁_bdd : BddBelow Y₁ := by
    obtain ⟨bs, hbs⟩ := hS_bdd
    refine ⟨(m : ℤ) * bs, ?_⟩
    rintro _ ⟨d, hd, _, ⟨s, hs, rfl⟩, rfl⟩
    have hd0 : 0 ≤ d := (hD hd).1
    have hmul : (m : ℤ) * bs ≤ (m : ℤ) * s := Int.mul_le_mul_of_nonneg_left (hbs hs) hm_pos.le
    dsimp only
    omega
  obtain ⟨bw, hbw⟩ :=
    PaperLib.MinimalAddComplement.bddBelow_eventuallyPeriodicSet
      ⟨0, fun _ hx ↦ (hXm hx).1⟩ hY₀_fin.bddBelow hY₁_bdd
  let J : Set ℤ := {j ∈ Set.Ico 0 (m : ℤ) | {c ∈ C | c % (m : ℤ) = j ∧ c < 0}.Infinite}
  have hbad_fin : {c ∈ C | c % (m : ℤ) ∉ J ∧ c < 0}.Finite := by
    have hS_fin : (Set.Ico 0 (m : ℤ) \ J).Finite :=
      (Set.finite_Ico 0 (m : ℤ)).subset Set.sdiff_subset
    refine (hS_fin.biUnion fun j hj ↦
      Set.not_infinite.mp fun hinf ↦ hj.2 ⟨hj.1, hinf⟩).subset ?_
    intro c hc
    refine Set.mem_biUnion (x := c % (m : ℤ)) ?_ ⟨hc.1, rfl, hc.2.2⟩
    exact ⟨⟨Int.emod_nonneg c hm_pos.ne', Int.emod_lt_of_pos c hm_pos⟩, hc.2.1⟩
  obtain ⟨bc, hbc⟩ := hbad_fin.bddBelow
  have hbad_lb : ∀ c ∈ C, c % (m : ℤ) ∉ J → min bc 0 ≤ c := by
    intro c hcC hnotJ
    by_cases hneg : c < 0
    · have hle : bc ≤ c := hbc ⟨hcC, hnotJ, hneg⟩
      omega
    · omega
  have hJ_unb :
      ∀ j ∈ J, ∀ (M c_excl : ℤ), ∃ c₁ ∈ C, c₁ ≠ c_excl ∧ c₁ % (m : ℤ) = j ∧ c₁ ≤ M := by
    intro j hj M c_excl
    by_contra hno
    push Not at hno
    refine hj.2 (((Set.finite_Ico M 0).insert c_excl).subset fun c hc ↦ ?_)
    by_cases hce : c = c_excl
    · exact Set.mem_insert_iff.mpr (Or.inl hce)
    · refine Set.mem_insert_iff.mpr (Or.inr ⟨?_, hc.2.2⟩)
      have hgt : M < c := hno c hc.1 hce hc.2.1
      omega
  have hJW_cov : (J + W).modResidues m = Set.Ico 0 (m : ℤ) := by
    apply Set.Subset.antisymm (PaperLib.MinimalAddComplement.modResidues_subset_Ico m _)
    intro i hi
    let B₀ : ℤ := min bc 0 + bw
    let k : ℤ := min (B₀ - 1 - i) 0
    let n : ℤ := i + (m : ℤ) * k
    have hk_nonpos : k ≤ 0 := min_le_right _ _
    have hmk_le : (m : ℤ) * k ≤ k := by
      simpa using Int.mul_le_mul_of_nonpos_right (by omega : (1 : ℤ) ≤ m) hk_nonpos
    have hn_lt : n < B₀ := by
      have hk_le : k ≤ B₀ - 1 - i := min_le_left _ _
      dsimp [n]
      omega
    obtain ⟨c, hcC, w, hwW, hcw⟩ := PaperLib.MinimalAddComplement.isAddComplement_iff.mp hCW n
    have hcj : c % (m : ℤ) ∈ J := by
      by_contra hnotJ
      have hcl : min bc 0 ≤ c := hbad_lb c hcC hnotJ
      have hwl : bw ≤ w := hbw hwW
      dsimp [B₀] at hn_lt
      omega
    refine PaperLib.MinimalAddComplement.mem_modResidues_iff.mpr
      ⟨hi.1, hi.2, c % (m : ℤ) + w, Set.mem_add.mpr ⟨c % (m : ℤ), hcj, w, hwW, rfl⟩, ?_⟩
    have hin_mod : i ≡ c + w [ZMOD m] := by
      rw [hcw, Int.modEq_iff_dvd]
      exact ⟨k, by dsimp [n]; omega⟩
    exact hin_mod.trans ((Int.mod_modEq c (m : ℤ)).symm.add Int.ModEq.rfl)
  let C₁ : Set ℤ := (J + Xm).modResidues m
  let C₂ : Set ℤ := (J + Y₁).modResidues m
  have hC₁C₂ : C₁ ∪ C₂ = Set.Ico 0 (m : ℤ) := by
    dsimp [C₁, C₂, Set.modResidues]
    rw [← PaperLib.MinimalAddComplement.modResidues_union, ← Set.add_union,
      PaperLib.MinimalAddComplement.modResidues_add hm,
      PaperLib.MinimalAddComplement.modResidues_union,
      PaperLib.MinimalAddComplement.modResidues_self_of_subset_Ico hXm,
      ← PaperLib.MinimalAddComplement.modResidues_eventuallyPeriodicSet hm hXm hY₀_mod,
      ← PaperLib.MinimalAddComplement.modResidues_add hm]
    exact hJW_cov
  have hC₁_rep : ∀ (n₀ c₀ : ℤ), n₀ % (m : ℤ) ∈ C₁ →
      ∃ c₁ ∈ C, c₁ ≠ c₀ ∧ ∃ w₁ ∈ W, c₁ + w₁ = n₀ := by
    intro n₀ c₀ hn₀C₁
    rcases PaperLib.MinimalAddComplement.mem_modResidues_iff.mp hn₀C₁ with ⟨_, _, s, hs, hs_mod⟩
    rcases Set.mem_add.mp hs with ⟨j, hj, x, hx, rfl⟩
    obtain ⟨c₁, hc₁C, hc₁_ne, hc₁_rem, hc₁_le⟩ := hJ_unb j hj (n₀ - x) c₀
    have hn_mod : n₀ ≡ j + x [ZMOD m] := (Int.mod_modEq n₀ (m : ℤ)).symm.trans hs_mod
    have hc₁_mod : c₁ ≡ j [ZMOD m] := hc₁_rem ▸ (Int.mod_modEq c₁ (m : ℤ)).symm
    have hdiff_mod : n₀ - c₁ ≡ x [ZMOD m] := by
      simpa [add_sub_cancel_left] using hn_mod.sub hc₁_mod
    obtain ⟨q, hq⟩ := exists_nat_mul_add_eq_of_modEq_le hm hdiff_mod (by omega)
    have hw₁W : n₀ - c₁ ∈ W :=
      PaperLib.MinimalAddComplement.mem_eventuallyPeriodicSet_iff.mpr (Or.inl ⟨q, x, hx, hq⟩)
    exact ⟨c₁, hc₁C, hc₁_ne, n₀ - c₁, hw₁W, add_sub_cancel c₁ n₀⟩
  by_cases hcase1 : C₂ ⊆ C₁
  · have hC₁_full : C₁ = Set.Ico 0 (m : ℤ) := by
      rw [← hC₁C₂, Set.union_eq_left.mpr hcase1]
    obtain ⟨c₀, hc₀C⟩ := hCW.nonempty_left
    obtain ⟨n₀, -, -, -, huniq⟩ := hC_uniq c₀ hc₀C
    have hn₀_in : n₀ % (m : ℤ) ∈ C₁ := by
      rw [hC₁_full]
      exact ⟨Int.emod_nonneg n₀ hm_pos.ne', Int.emod_lt_of_pos n₀ hm_pos⟩
    obtain ⟨c₁, hc₁C, hc₁_ne, w₁, hw₁W, hcw₁⟩ := hC₁_rep n₀ c₀ hn₀_in
    exact huniq c₁ hc₁C hc₁_ne w₁ hw₁W hcw₁.symm
  · have hJ_ne : J.Nonempty := by
      have h0 : (0 : ℤ) ∈ (J + W).modResidues m := by
        rw [hJW_cov]
        exact ⟨le_rfl, hm_pos⟩
      rcases PaperLib.MinimalAddComplement.mem_modResidues_iff.mp h0 with
        ⟨_, _, _, ⟨j, hj, _, -, rfl⟩, -⟩
      exact ⟨j, hj⟩
    obtain ⟨j₀, hj₀⟩ := hJ_ne
    obtain ⟨c₀, hc₀_mem⟩ := hj₀.2.nonempty
    have hc₀C : c₀ ∈ C := hc₀_mem.1
    have hc₀_rem : c₀ % (m : ℤ) = j₀ := hc₀_mem.2.1
    obtain ⟨n₀, w₀, hw₀W, hn₀_eq, huniq⟩ := hC_uniq c₀ hc₀C
    by_cases hsub1 : n₀ % (m : ℤ) ∈ C₁
    · obtain ⟨c₁, hc₁C, hc₁_ne, w₁, hw₁W, hcw₁⟩ := hC₁_rep n₀ c₀ hsub1
      exact huniq c₁ hc₁C hc₁_ne w₁ hw₁W hcw₁.symm
    · let i : ℤ := n₀ % (m : ℤ)
      have hi_Ico : i ∈ Set.Ico 0 (m : ℤ) :=
        ⟨Int.emod_nonneg n₀ hm_pos.ne', Int.emod_lt_of_pos n₀ hm_pos⟩
      let Cmod : Set ℤ := C.modResidues m
      let Gc : ℤ → Set ℤ := fun c ↦ {g : ℤ | c + (m : ℤ) * g ∈ C}
      let kcd : ℤ → ℤ → ℤ := fun c d ↦ (c + d - i) / (m : ℤ)
      have hkcd_eq : ∀ c d : ℤ, c + d ≡ i [ZMOD m] → c + d = i + (m : ℤ) * kcd c d := by
        intro c d hmod
        obtain ⟨q, hq⟩ := hmod.symm.dvd
        have hdiv : kcd c d = q := by
          dsimp [kcd]
          have hsub : c + d - i = (m : ℤ) * q := by omega
          rw [hsub, Int.mul_ediv_cancel_left q hm_pos.ne']
        rw [hdiv]
        omega
      let Gtilde : Set ℤ :=
        {g : ℤ | ∃ c ∈ Cmod, ∃ d ∈ D, c + d ≡ i [ZMOD m] ∧ ∃ g' ∈ Gc c, g = kcd c d + g'}
      let B_lo : ℤ := min bc 0 + bw
      have hray : Set.Iic ((B_lo - 1 - i) / (m : ℤ) - 1) ⊆ Gtilde + S := by
        intro r hr
        have hr_le : r ≤ (B_lo - 1 - i) / (m : ℤ) - 1 := hr
        let n : ℤ := i + (m : ℤ) * r
        have hn_lt : n < B_lo := by
          have hdiv := Int.mul_ediv_add_emod (B_lo - 1 - i) (m : ℤ)
          have hrem : 0 ≤ (B_lo - 1 - i) % (m : ℤ) := Int.emod_nonneg _ hm_pos.ne'
          have hmul : (m : ℤ) * r ≤ (m : ℤ) * ((B_lo - 1 - i) / (m : ℤ) - 1) :=
            Int.mul_le_mul_of_nonneg_left hr_le hm_pos.le
          rw [mul_sub, mul_one] at hmul
          dsimp [n]
          omega
        obtain ⟨c, hcC, w, hwW, hcw⟩ := PaperLib.MinimalAddComplement.isAddComplement_iff.mp hCW n
        have hcr_J : c % (m : ℤ) ∈ J := by
          by_contra hnotJ
          have hcl : min bc 0 ≤ c := hbad_lb c hcC hnotJ
          have hwl : bw ≤ w := hbw hwW
          dsimp [B_lo] at hn_lt
          omega
        have hw_Y₁ : w ∈ Y₁ := by
          rcases PaperLib.MinimalAddComplement.mem_eventuallyPeriodicSet_iff.mp hwW with
            ⟨q, x, hx, rfl⟩ | hwY₀ | hwY₁
          · exfalso
            refine hsub1 (PaperLib.MinimalAddComplement.mem_modResidues_iff.mpr
              ⟨hi_Ico.1, hi_Ico.2, c % (m : ℤ) + x,
                Set.mem_add.mpr ⟨c % (m : ℤ), hcr_J, x, hx, rfl⟩, ?_⟩)
            have hin : i ≡ c + ((m : ℤ) * q + x) [ZMOD m] := by
              rw [hcw, Int.modEq_iff_dvd]
              exact ⟨r, by dsimp [n]; omega⟩
            refine hin.trans ((Int.mod_modEq c (m : ℤ)).symm.add ?_)
            rw [Int.modEq_iff_dvd]
            exact ⟨-q, by rw [mul_neg]; omega⟩
          · exfalso
            have hx_mem : w % (m : ℤ) ∈ Xm := by
              refine hY₀_mod ?_
              change w % (m : ℤ) ∈ PaperLib.MinimalAddComplement.modResidues m Y₀
              rw [PaperLib.MinimalAddComplement.modResidues_eq_image_emod hm Y₀]
              exact Set.mem_image_of_mem _ hwY₀
            refine hsub1 (PaperLib.MinimalAddComplement.mem_modResidues_iff.mpr
              ⟨hi_Ico.1, hi_Ico.2, c % (m : ℤ) + w % (m : ℤ),
                Set.mem_add.mpr ⟨c % (m : ℤ), hcr_J, w % (m : ℤ), hx_mem, rfl⟩, ?_⟩)
            have hin : i ≡ c + w [ZMOD m] := by
              rw [hcw, Int.modEq_iff_dvd]
              exact ⟨r, by dsimp [n]; omega⟩
            exact hin.trans ((Int.mod_modEq c (m : ℤ)).symm.add (Int.mod_modEq w (m : ℤ)).symm)
          · exact hwY₁
        rcases Set.mem_add.mp hw_Y₁ with ⟨d, hd, _, ⟨s, hs, rfl⟩, rfl⟩
        have hc_mod_mem : c % (m : ℤ) ∈ Cmod := by
          change c % (m : ℤ) ∈ PaperLib.MinimalAddComplement.modResidues m C
          rw [PaperLib.MinimalAddComplement.modResidues_eq_image_emod hm C]
          exact Set.mem_image_of_mem _ hcC
        have hcd_mod : c % (m : ℤ) + d ≡ i [ZMOD m] := by
          have hin : c + (d + (m : ℤ) * s) ≡ i [ZMOD m] := by
            rw [hcw, Int.modEq_iff_dvd]
            exact ⟨-r, by dsimp [n]; rw [mul_neg]; omega⟩
          have hc_eq : c % (m : ℤ) ≡ c [ZMOD m] := Int.mod_modEq c (m : ℤ)
          have hd_eq : d ≡ d + (m : ℤ) * s [ZMOD m] := by
            rw [Int.modEq_iff_dvd]
            exact ⟨s, by omega⟩
          exact (hc_eq.add hd_eq).trans hin
        let g' : ℤ := c / (m : ℤ)
        have hg'_mem : g' ∈ Gc (c % (m : ℤ)) := by
          change c % (m : ℤ) + (m : ℤ) * (c / (m : ℤ)) ∈ C
          have hdiv := Int.mul_ediv_add_emod c (m : ℤ)
          rwa [add_comm, hdiv]
        refine Set.mem_add.mpr ⟨kcd (c % (m : ℤ)) d + g',
          ⟨c % (m : ℤ), hc_mod_mem, d, hd, hcd_mod, g', hg'_mem, rfl⟩, s, hs, ?_⟩
        have hcd_eq := hkcd_eq (c % (m : ℤ)) d hcd_mod
        have hdiv := Int.mul_ediv_add_emod c (m : ℤ)
        have hmul_eq : (m : ℤ) * (kcd (c % (m : ℤ)) d + g' + s) = (m : ℤ) * r := by
          dsimp [n, g'] at hcw ⊢
          rw [mul_add, mul_add]
          omega
        exact mul_left_cancel₀ hm_pos.ne' hmul_eq
      have hw₀_Y₁ : w₀ ∈ Y₁ := by
        rcases PaperLib.MinimalAddComplement.mem_eventuallyPeriodicSet_iff.mp hw₀W with
          ⟨q, x, hx, rfl⟩ | hw₀Y₀ | hw₀Y₁
        · exfalso
          refine hsub1 (PaperLib.MinimalAddComplement.mem_modResidues_iff.mpr
            ⟨hi_Ico.1, hi_Ico.2, j₀ + x, Set.mem_add.mpr ⟨j₀, hj₀, x, hx, rfl⟩, ?_⟩)
          have hn_mod : i ≡ c₀ + ((m : ℤ) * q + x) [ZMOD m] :=
            hn₀_eq ▸ Int.mod_modEq n₀ (m : ℤ)
          have hc₀_mod : c₀ ≡ j₀ [ZMOD m] := hc₀_rem ▸ (Int.mod_modEq c₀ (m : ℤ)).symm
          refine hn_mod.trans (hc₀_mod.add ?_)
          rw [Int.modEq_iff_dvd]
          exact ⟨-q, by rw [mul_neg]; omega⟩
        · exfalso
          have hx_mem : w₀ % (m : ℤ) ∈ Xm := by
            refine hY₀_mod ?_
            change w₀ % (m : ℤ) ∈ PaperLib.MinimalAddComplement.modResidues m Y₀
            rw [PaperLib.MinimalAddComplement.modResidues_eq_image_emod hm Y₀]
            exact Set.mem_image_of_mem _ hw₀Y₀
          refine hsub1 (PaperLib.MinimalAddComplement.mem_modResidues_iff.mpr
            ⟨hi_Ico.1, hi_Ico.2, j₀ + w₀ % (m : ℤ),
              Set.mem_add.mpr ⟨j₀, hj₀, w₀ % (m : ℤ), hx_mem, rfl⟩, ?_⟩)
          have hn_mod : i ≡ c₀ + w₀ [ZMOD m] := hn₀_eq ▸ Int.mod_modEq n₀ (m : ℤ)
          have hc₀_mod : c₀ ≡ j₀ [ZMOD m] := hc₀_rem ▸ (Int.mod_modEq c₀ (m : ℤ)).symm
          exact hn_mod.trans (hc₀_mod.add (Int.mod_modEq w₀ (m : ℤ)).symm)
        · exact hw₀Y₁
      rcases Set.mem_add.mp hw₀_Y₁ with ⟨d, hd, _, ⟨s, hs, rfl⟩, rfl⟩
      have hj₀_Cmod : j₀ ∈ Cmod := by
        change j₀ ∈ PaperLib.MinimalAddComplement.modResidues m C
        rw [← hc₀_rem, PaperLib.MinimalAddComplement.modResidues_eq_image_emod hm C]
        exact Set.mem_image_of_mem _ hc₀C
      have hj₀d_mod : j₀ + d ≡ i [ZMOD m] := by
        have hn_mod : c₀ + (d + (m : ℤ) * s) ≡ i [ZMOD m] :=
          hn₀_eq ▸ (Int.mod_modEq n₀ (m : ℤ)).symm
        have hc₀_mod : j₀ ≡ c₀ [ZMOD m] := hc₀_rem ▸ Int.mod_modEq c₀ (m : ℤ)
        have hd_mod : d ≡ d + (m : ℤ) * s [ZMOD m] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨s, by omega⟩
        exact (hc₀_mod.add hd_mod).trans hn_mod
      let g' : ℤ := c₀ / (m : ℤ)
      have hg'_mem : g' ∈ Gc j₀ := by
        change j₀ + (m : ℤ) * (c₀ / (m : ℤ)) ∈ C
        have hdiv := Int.mul_ediv_add_emod c₀ (m : ℤ)
        rw [← hc₀_rem, add_comm, hdiv]
        exact hc₀C
      let g : ℤ := kcd j₀ d + g'
      have hg_mem : g ∈ Gtilde := ⟨j₀, hj₀_Cmod, d, hd, hj₀d_mod, g', hg'_mem, rfl⟩
      have hdel := hS Gtilde ⟨(B_lo - 1 - i) / (m : ℤ) - 1, hray⟩ g hg_mem
      have hgs_mem : g + s ∈ (Gtilde \ {g}) + S := by
        rw [hdel]
        exact Set.mem_add.mpr ⟨g, hg_mem, s, hs, rfl⟩
      rcases Set.mem_add.mp hgs_mem with ⟨g₁, ⟨hg₁_mem, hg₁_ne⟩, s₁, hs₁, hg₁s₁⟩
      rcases hg₁_mem with ⟨c₁', hc₁'_Cmod, d₁, hd₁, hc₁d₁_mod, g₁', hg₁'_Gc, rfl⟩
      have hc₁_C : c₁' + (m : ℤ) * g₁' ∈ C := hg₁'_Gc
      have hw₁_W : d₁ + (m : ℤ) * s₁ ∈ W :=
        PaperLib.MinimalAddComplement.mem_eventuallyPeriodicSet_iff.mpr
          (Or.inr (Or.inr (Set.mem_add.mpr ⟨d₁, hd₁, (m : ℤ) * s₁, ⟨s₁, hs₁, rfl⟩, rfl⟩)))
      have hn₀_rep : n₀ = (c₁' + (m : ℤ) * g₁') + (d₁ + (m : ℤ) * s₁) := by
        have hdiv₀ := Int.mul_ediv_add_emod c₀ (m : ℤ)
        have hcd₀ := hkcd_eq j₀ d hj₀d_mod
        have hcd₁ := hkcd_eq c₁' d₁ hc₁d₁_mod
        have hmul_eq : (m : ℤ) * (kcd c₁' d₁ + g₁' + s₁) = (m : ℤ) * (kcd j₀ d + g' + s) :=
          congrArg (fun x ↦ (m : ℤ) * x) hg₁s₁
        rw [mul_add, mul_add, mul_add, mul_add] at hmul_eq
        dsimp only [g'] at hn₀_eq hmul_eq ⊢
        omega
      have hc₁_eq_c₀ : c₁' + (m : ℤ) * g₁' = c₀ := by
        by_contra hne
        exact huniq (c₁' + (m : ℤ) * g₁') hc₁_C hne (d₁ + (m : ℤ) * s₁) hw₁_W hn₀_rep
      have hc₁'_Ico : c₁' ∈ Set.Ico 0 (m : ℤ) :=
        PaperLib.MinimalAddComplement.modResidues_subset_Ico m C hc₁'_Cmod
      have hc₁'_eq_j₀ : c₁' = j₀ := by
        have hmod : c₁' ≡ c₀ [ZMOD m] := by
          rw [← hc₁_eq_c₀, Int.modEq_iff_dvd]
          exact ⟨g₁', by omega⟩
        rw [← hc₀_rem, emod_eq_of_mem_Ico_modEq hc₁'_Ico hmod]
      have hg₁'_eq_g' : g₁' = g' := by
        have hdiv₀ := Int.mul_ediv_add_emod c₀ (m : ℤ)
        have hmul : (m : ℤ) * g₁' = (m : ℤ) * g' := by
          dsimp [g']
          omega
        exact mul_left_cancel₀ hm_pos.ne' hmul
      have hd₁_mod_d : d₁ ≡ d [ZMOD m] := by
        have h1 : j₀ + d₁ ≡ j₀ + d [ZMOD m] := (hc₁'_eq_j₀ ▸ hc₁d₁_mod).trans hj₀d_mod.symm
        simpa [add_sub_cancel_left] using h1.sub_left j₀
      have hd₁_eq_d : d₁ = d := by
        rw [← Int.emod_eq_of_lt (hD hd₁).1 (hD hd₁).2, ← Int.emod_eq_of_lt (hD hd).1 (hD hd).2]
        exact hd₁_mod_d.eq
      have hg₁_eq_g : kcd c₁' d₁ + g₁' = g := by
        dsimp [g]
        rw [hc₁'_eq_j₀, hd₁_eq_d, hg₁'_eq_g']
      exact hg₁_ne hg₁_eq_g

end Proposition1

/-! ### 3. Arithmetic-progression-tail theorem and concrete non-vacuity witness -/

section Theorem2

/-- For every positive integer `k`, the set `kℕ = {(k : ℤ) * n | n : ℕ}` satisfies the left-ray
single-element-deletion condition: whenever `Set.Iic nG ⊆ G + kℕ`, deleting any `g ∈ G` leaves
`G + kℕ` unchanged. -/
theorem add_ray_nonminimal_nat_mul {k : ℕ} (hk : 0 < k) :
    ∀ G : Set ℤ, (∃ nG : ℤ, Set.Iic nG ⊆ G + (fun n : ℕ ↦ (k : ℤ) * n) '' Set.univ) →
      ∀ g ∈ G,
        (G \ {g}) + (fun n : ℕ ↦ (k : ℤ) * n) '' Set.univ =
          G + (fun n : ℕ ↦ (k : ℤ) * n) '' Set.univ := by
  intro G ⟨nG, hray⟩ g _
  apply Set.Subset.antisymm (Set.add_subset_add_right Set.sdiff_subset)
  rintro n ⟨g', hg', _, ⟨n', -, rfl⟩, rfl⟩
  by_cases hgg' : g' = g
  · rw [hgg']
    let t : ℕ := (g - nG).toNat + 1
    have ht_pos : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
    have hgt_le : g - (k : ℤ) * t ≤ nG := by
      have hk1 : (1 : ℤ) ≤ k := by omega
      have hmul : (t : ℤ) ≤ (k : ℤ) * t := by
        simpa using Int.mul_le_mul_of_nonneg_right hk1 (Int.natCast_nonneg t)
      dsimp [t] at hmul ⊢
      omega
    obtain ⟨g₁, hg₁, _, ⟨ℓ, -, rfl⟩, hg₁_eq⟩ := Set.mem_add.mp (hray hgt_le)
    dsimp only at hg₁_eq
    have hg₁_ne : g₁ ≠ g := by
      have hpos : (0 : ℤ) < (k : ℤ) * (t + ℓ : ℕ) :=
        Int.mul_pos (Int.natCast_pos.mpr hk) (Int.natCast_pos.mpr (by omega))
      rw [Nat.cast_add, mul_add] at hpos
      omega
    refine Set.mem_add.mpr
      ⟨g₁, ⟨hg₁, hg₁_ne⟩, (k : ℤ) * ((n' + t + ℓ : ℕ) : ℤ), ⟨n' + t + ℓ, Set.mem_univ _, rfl⟩, ?_⟩
    rw [Nat.cast_add, Nat.cast_add, mul_add, mul_add]
    dsimp only
    omega
  · exact Set.mem_add.mpr ⟨g', ⟨hg', hgg'⟩, (k : ℤ) * n', ⟨n', Set.mem_univ _, rfl⟩, rfl⟩

/-- **Chen–Ding arithmetic-tail non-minimality theorem**: Let
`W = Set.eventuallyPeriodicSet m Xm Y₀ (D + mkℕ)` with `0 < m`, `0 < k`, `Xm, D ⊆ [0, m)`, and
`Y₀` finite with `Y₀.modResidues m ⊆ Xm`. Then `W` admits no minimal additive complement in `ℤ`. -/
theorem chen_ding_theorem2 {m k : ℕ} {Xm Y₀ D : Set ℤ}
    (hm : 0 < m) (hk : 0 < k)
    (hXm : Xm ⊆ Set.Ico 0 (m : ℤ))
    (hY₀_fin : Y₀.Finite) (hY₀_mod : Y₀.modResidues m ⊆ Xm)
    (hD : D ⊆ Set.Ico 0 (m : ℤ)) :
    ¬ MinimalComplement.HasMinimalAddComplement (Set.eventuallyPeriodicSet m Xm Y₀
        (D + (fun n : ℕ ↦ (m : ℤ) * (k : ℤ) * n) '' Set.univ)) := by
  let S : Set ℤ := (fun n : ℕ ↦ (k : ℤ) * n) '' Set.univ
  have himg : (fun s : ℤ ↦ (m : ℤ) * s) '' S =
      (fun n : ℕ ↦ (m : ℤ) * (k : ℤ) * n) '' Set.univ := by
    ext x
    simp only [S, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, mul_assoc (m : ℤ) (k : ℤ) (n : ℤ)⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(k : ℤ) * n, ⟨n, rfl⟩, (mul_assoc (m : ℤ) (k : ℤ) (n : ℤ)).symm⟩
  rw [← himg]
  exact chen_ding_proposition1 hm hXm hY₀_fin hY₀_mod hD (add_ray_nonminimal_nat_mul hk)

/-- Non-vacuity witness: `W = (3ℕ + {0}) ∪ {-3} ∪ ({1} + 6ℕ)` has nonempty negative `Y₀ = {-3}`,
residue-disjoint infinite `Y₁ = {1} + 6ℕ`, and admits no minimal additive complement in `ℤ`. -/
theorem theorem2_witness_nonempty_infinite :
    ({-3} : Set ℤ) ⊆ {z : ℤ | z < 0} ∧
      Disjoint ((({1} : Set ℤ) +
        (fun n : ℕ ↦ (3 : ℤ) * (2 : ℤ) * n) '' Set.univ).modResidues 3) ({0} : Set ℤ) ∧
      (({1} : Set ℤ) + (fun n : ℕ ↦ (3 : ℤ) * (2 : ℤ) * n) '' Set.univ).Infinite ∧
      ¬ MinimalComplement.HasMinimalAddComplement
        (Set.eventuallyPeriodicSet 3 ({0} : Set ℤ) ({-3} : Set ℤ)
          (({1} : Set ℤ) +
            (fun n : ℕ ↦ (3 : ℤ) * (2 : ℤ) * n) '' Set.univ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    change (-3 : ℤ) < 0
    omega
  · rw [Set.disjoint_left]
    intro i hi hi0
    rw [Set.mem_singleton_iff] at hi0
    subst hi0
    rcases PaperLib.MinimalAddComplement.mem_modResidues_iff.mp hi with ⟨_, _, a, ha, hmod⟩
    rcases Set.mem_add.mp ha with ⟨d, hd, _, ⟨n, -, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hd
    subst hd
    rw [Int.ModEq] at hmod
    dsimp only at hmod
    omega
  · have hinj : Function.Injective (fun n : ℕ ↦ (1 : ℤ) + (3 : ℤ) * (2 : ℤ) * n) := by
      intro a b hab
      dsimp only at hab
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    exact Set.mem_add.mpr ⟨1, rfl, (3 : ℤ) * (2 : ℤ) * n, ⟨n, Set.mem_univ _, rfl⟩, rfl⟩
  · refine chen_ding_theorem2 (by decide) (by decide) ?_ (Set.finite_singleton (-3)) ?_ ?_
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp
    · intro i hi
      rcases PaperLib.MinimalAddComplement.mem_modResidues_iff.mp hi with ⟨h0, h3, a, ha, hmod⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      rw [Int.ModEq] at hmod
      rw [Set.mem_singleton_iff]
      omega
    · intro d hd
      rw [Set.mem_singleton_iff] at hd
      subst hd
      simp

end Theorem2

end Papers.arxiv_2407_04388
