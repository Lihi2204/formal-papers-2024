module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Solovay reducibility implies
   S2a-reducibility", arXiv:2408.04074, https://arxiv.org/abs/2408.04074. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04074.Definitions

import PaperLib.Computability.Halting.Completeness
import TauCeti.Computability.RE

/-!
# Main Theorems: Solovay Reducibility Implies $S_{2a}$-Reducibility and Counterexamples

This module formalizes the main theorems of Ivan Titov, *"Solovay reducibility implies
S2a-reducibility"* (`arXiv:2408.04074v1`), in the $[0, 1)$ unit-interval setting of
`Papers.arxiv_2408_04074.Definitions`, together with exact boundary and constant counterexamples:

- **Downward closure of left-c.e. reals under Solovay reducibility**: proved for $\beta > 0$
  (`unitLeftComputable_of_solovayReducibleWith`, `unitLeftComputable_of_solovayReducible`), along
  with the counterexample at $\beta = 0$ (`solovayReducible_zero_of_mem_Ico`,
  `closure_of_left_ce_fails_at_zero`).
- **Solovay reducibility implies $S_{2a}$-reducibility**:
  - Exact Solovay constant $c$ preserved when $c$ is left-computable
    (`unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputableConst`).
  - Exact Solovay constant $c$ preserved for arbitrary real $c$ when $\beta > 0$ is left-c.e.
    (`unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputable`).
  - Unconditional tight relaxation for every $c' > c$ when $\beta > 0$ is c.a.
    (`unitS2aReducibleWith_of_solovayReducibleWith_lt`) and unparametrized implication
    (`unitS2aReducible_of_solovayReducible`).
  - Counterexample to exact-constant preservation at $\beta > 0$ for non-left-c.e. constants $c$
    (`the_theorem_exact_const_counterexample`), and boundary failure at $\beta = 0$
    (`the_theorem_fails_at_zero`).
- **Strict separation of $S_{2a}$-reducibility from Solovay reducibility**: complement separation
  `unitS2a_and_not_solovay_complement`, existential witness `exists_unit_s2a_and_not_solovay`, and
  positive non-vacuity witness `exists_strictly_positive_solovay_s2a_witness`.

## Main declarations

- `Papers.arxiv_2408_04074.unitLeftComputable_of_solovayReducibleWith`,
  `Papers.arxiv_2408_04074.unitLeftComputable_of_solovayReducible`,
  `Papers.arxiv_2408_04074.solovayReducible_zero_of_mem_Ico`,
  `Papers.arxiv_2408_04074.closure_of_left_ce_fails_at_zero`.
- `Papers.arxiv_2408_04074.unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputableConst`,
  `Papers.arxiv_2408_04074.unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputable`,
  `Papers.arxiv_2408_04074.unitS2aReducibleWith_of_solovayReducibleWith_lt`,
  `Papers.arxiv_2408_04074.unitS2aReducible_of_solovayReducible`,
  `Papers.arxiv_2408_04074.the_theorem_exact_const_counterexample`,
  `Papers.arxiv_2408_04074.the_theorem_fails_at_zero`.
- `Papers.arxiv_2408_04074.unitS2a_and_not_solovay_complement`,
  `Papers.arxiv_2408_04074.exists_unit_s2a_and_not_solovay`,
  `Papers.arxiv_2408_04074.exists_strictly_positive_solovay_s2a_witness`.

## Source correspondence

- `main.tex` (`arXiv:2408.04074v1`):
  - Section 1, Proposition 1.4 (`\label{closure-of-left-ce}`).
  - Section 2 (`\label{m-implies-2a}`), Theorem 2.1 (`\label{the-theorem}`).
  - Section 2, Proposition 2.2 (`1 - \alpha \le_S^{2a} \alpha` and
    `1 - \alpha \not\le_S \alpha`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2408_04074

private lemma computable_rat_max' : Computable₂ (Max.max : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond Computability.computablePred_rat_le.decide
    Computable.snd Computable.fst).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private def ratRunningMax (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | n + 1 => Max.max (ratRunningMax f n) (f (n + 1))

private lemma computable_ratRunningMax {f : ℕ → ℚ} (hf : Computable f) :
    Computable (ratRunningMax f) :=
  (Computable.nat_rec Computable.id (Computable.const (f 0))
    (computable_rat_max'.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).of_eq fun n ↦ by
    induction n with | zero => rfl | succ n ih => exact congrArg (Max.max · (f (n + 1))) ih

private lemma monotone_ratRunningMax (f : ℕ → ℚ) : Monotone (ratRunningMax f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma le_ratRunningMax (f : ℕ → ℚ) : ∀ n : ℕ, f n ≤ ratRunningMax f n
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

private lemma ratRunningMax_le_of_forall_le {f : ℕ → ℚ} {x : ℝ}
    (hf : ∀ n : ℕ, (f n : ℝ) ≤ x) : ∀ n : ℕ, (ratRunningMax f n : ℝ) ≤ x
  | 0 => hf 0
  | n + 1 => by
    rw [ratRunningMax, Rat.cast_max]
    exact max_le (ratRunningMax_le_of_forall_le hf n) (hf (n + 1))

private lemma computablePred_rat_mem_Ico' :
    ComputablePred fun q : ℚ ↦ q ∈ Set.Ico (0 : ℚ) 1 := by
  have h1 : ComputablePred fun q : ℚ ↦ (0 : ℚ) ≤ q :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun q ↦ ((0 : ℚ), q), (Computable.const (0 : ℚ)).pair Computable.id, fun _ ↦ Iff.rfl⟩
      Computability.computablePred_rat_le
  have h2 : ComputablePred fun q : ℚ ↦ q < (1 : ℚ) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun q ↦ (q, (1 : ℚ)), Computable.id.pair (Computable.const (1 : ℚ)), fun _ ↦ Iff.rfl⟩
      Computability.computablePred_rat_lt
  exact (h1.and h2).of_eq fun _ ↦ Set.mem_Ico.symm

private lemma partrec_none_rat' : Partrec fun _ : ℚ ↦ (Part.none : Part ℚ) :=
  Partrec.const' Part.none

private lemma computable_nat_add_const' (N : ℕ) : Computable fun n : ℕ ↦ n + N :=
  Primrec.nat_add.to_comp.comp Computable.id (Computable.const N)

private lemma unitSolovayReducibleWith_sq {β c : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hc : 2 * β ≤ c) :
    UnitSolovayReducibleWith c (β ^ 2) β := by
  classical
  let g : ℚ →. ℚ := fun q ↦ cond (decide (q ∈ Set.Ico (0 : ℚ) 1)) (Part.some (q ^ 2)) Part.none
  have hsq : Computable fun q : ℚ ↦ q ^ 2 :=
    (Computability.computable_rat_mul.comp Computable.id Computable.id).of_eq fun q ↦
      (sq q).symm
  have hg : Partrec g :=
    Partrec.cond (computablePred_rat_mem_Ico'.decide.comp Computable.id) hsq.partrec
      partrec_none_rat'
  have hdom : ∀ q y : ℚ, y ∈ g q → q ∈ Set.Ico (0 : ℚ) 1 ∧ y ∈ Set.Ico (0 : ℚ) 1 := by
    intro q y hy
    by_cases hq : q ∈ Set.Ico (0 : ℚ) 1
    · simp only [g, hq, decide_true, Bool.cond_true, Part.mem_some_iff] at hy
      subst hy
      exact ⟨hq, sq_nonneg q, by nlinarith [hq.1, hq.2]⟩
    · simp only [g, hq, decide_false, Bool.cond_false, Part.notMem_none] at hy
  have hβ2 : β ^ 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨sq_nonneg β, by nlinarith [hβ.1, hβ.2]⟩
  refine unitSolovayReducibleWith_iff.mpr
    ⟨hβ2, ⟨hβ.1.le, hβ.2⟩, g, hg, hdom, fun q hq ↦ ?_⟩
  obtain ⟨hqIco, hqβ⟩ := mem_unitLeftCut_iff.mp hq
  refine ⟨q ^ 2, ?_, ?_, ?_⟩
  · simp only [g, hqIco, decide_true, Bool.cond_true, Part.mem_some_iff]
  · rw [Rat.cast_pow, sub_pos]
    have hq0 : 0 ≤ (q : ℝ) := Rat.cast_nonneg.mpr hqIco.1
    nlinarith [hqβ]
  · rw [Rat.cast_pow]
    have hq0 : 0 ≤ (q : ℝ) := Rat.cast_nonneg.mpr hqIco.1
    have hdiff : 0 < β - (q : ℝ) := sub_pos.mpr hqβ
    have hsum : β + (q : ℝ) < c := by linarith [hqβ]
    calc β ^ 2 - (q : ℝ) ^ 2 = (β - q) * (β + q) := by ring
      _ < (β - q) * c := mul_lt_mul_of_pos_left hsum hdiff
      _ = c * (β - q) := mul_comm _ _

/-! ### Downward closure of left-c.e. reals and boundary failure at $\beta = 0$ -/

section ClosureOfLeftCE

/-- Downward closure of unit-interval left-c.e. reals under Solovay reducibility for positive
targets $\beta > 0$. -/
theorem unitLeftComputable_of_solovayReducibleWith {c α β : ℝ} (hβpos : 0 < β)
    (hβ : IsUnitLeftComputable β) (hS : UnitSolovayReducibleWith c α β) :
    IsUnitLeftComputable α :=
  isUnitLeftComputable_iff_mem_Ico.mpr
    ⟨hS.mem_Ico_left, Computability.IsLeftComputableReal.of_isSolovayReducibleWith
      hβ.isLeftComputableReal (hS.to_isSolovayReducibleWith hβpos)⟩

/-- Unparametrized downward closure of unit-interval left-c.e. reals under Solovay reducibility
for positive targets $\beta > 0$. -/
theorem unitLeftComputable_of_solovayReducible {α β : ℝ} (hβpos : 0 < β)
    (hβ : IsUnitLeftComputable β) (hS : UnitSolovayReducible α β) :
    IsUnitLeftComputable α :=
  let ⟨_, hc⟩ := unitSolovayReducible_iff.mp hS
  unitLeftComputable_of_solovayReducibleWith hβpos hβ hc

/-- Every $\alpha \in [0, 1)$ is unit-interval Solovay reducible to $0$ with any real constant $c$,
witnessed by the nowhere-defined partial recursive function because `unitLeftCut 0 = ∅`. -/
theorem solovayReducible_zero_of_mem_Ico (α : ℝ) (hα : α ∈ Set.Ico (0 : ℝ) 1) (c : ℝ) :
    UnitSolovayReducibleWith c α 0 := by
  refine unitSolovayReducibleWith_iff.mpr
    ⟨hα, ⟨le_rfl, zero_lt_one⟩, fun _ ↦ Part.none, partrec_none_rat', ?_, ?_⟩
  · intro _ _ hy
    exact absurd hy (Part.notMem_none _)
  · intro q hq
    rw [unitLeftCut_eq_empty_of_nonpos le_rfl] at hq
    exact absurd hq (Set.notMem_empty q)

/-- Counterexample showing that downward closure of left-c.e. reals under unit-interval Solovay
reducibility fails at the boundary $\beta = 0$. -/
theorem closure_of_left_ce_fails_at_zero :
    ∃ α β : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧
      IsUnitLeftComputable β ∧ UnitSolovayReducible α β ∧ ¬ IsUnitLeftComputable α := by
  obtain ⟨α, hα, hnotCA⟩ := exists_not_isUnitComputablyApproximable
  refine ⟨α, 0, hα, ⟨le_rfl, zero_lt_one⟩, ?_,
    unitSolovayReducible_iff.mpr ⟨1, solovayReducible_zero_of_mem_Ico α hα 1⟩, ?_⟩
  · simpa only [Rat.cast_zero] using isUnitLeftComputable_ratCast ⟨le_rfl, zero_lt_one⟩
  · exact fun hL ↦ hnotCA hL.isUnitComputablyApproximable

end ClosureOfLeftCE

/-! ### Solovay reducibility implies $S_{2a}$-reducibility and exact-constant counterexample -/

section SolovayImpliesS2a

/-- Exact-constant Solovay-to-$S_{2a}$ implication on $[0, 1)$ when $\beta > 0$ and the Solovay
constant $c$ is left-computable. -/
theorem unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputableConst {c α β : ℝ}
    (hβpos : 0 < β) (hβ : IsUnitComputablyApproximable β)
    (hc : Computability.IsLeftComputableReal c) (hS : UnitSolovayReducibleWith c α β) :
    IsUnitComputablyApproximable α ∧ UnitS2aReducibleWith c α β := by
  have hαIco : α ∈ Set.Ico (0 : ℝ) 1 := hS.mem_Ico_left
  have hβIco : β ∈ Set.Ico (0 : ℝ) 1 := hS.mem_Ico_right
  obtain ⟨hαCA, hS2a⟩ := Computability.isS2aReducibleWith_of_isSolovayReducibleWith
    hβ.isComputablyApproximableReal hc (hS.to_isSolovayReducibleWith hβpos)
  exact ⟨isUnitComputablyApproximable_iff_mem_Ico.mpr ⟨hαIco, hαCA⟩,
    (unitS2aReducibleWith_iff_isS2aReducibleWith hαIco hβIco).mpr hS2a⟩

/-- Exact-constant Solovay-to-$S_{2a}$ implication on $[0, 1)$ for any real Solovay constant $c$
when the target $\beta > 0$ is unit-interval left-c.e. -/
theorem unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputable {c α β : ℝ}
    (hβpos : 0 < β) (hβ : IsUnitLeftComputable β) (hS : UnitSolovayReducibleWith c α β) :
    IsUnitComputablyApproximable α ∧ UnitS2aReducibleWith c α β := by
  have hc : 0 < c := hS.pos_const hβpos
  obtain ⟨b, hb_left, hb_strict⟩ :=
    (isUnitLeftComputable_iff_strictMono hβpos hβ.mem_Ico.2).mp hβ
  obtain ⟨hαIco, _, g, hg_part, hg_dom, hg_spec⟩ := unitSolovayReducibleWith_iff.mp hS
  have hb_lt : ∀ n : ℕ, (b n : ℝ) < β := fun n ↦
    lt_of_lt_of_le (Rat.cast_lt.mpr (hb_strict (Nat.lt_succ_self n)))
      (ge_of_tendsto hb_left.to_isUnitCompApprox.tendsto
        (Filter.eventually_ge_atTop (n + 1) |>.mono fun _ hm ↦
          Rat.cast_le.mpr (hb_strict.monotone hm)))
  have hdom : ∀ n : ℕ, (g (b n)).Dom := fun n ↦
    let ⟨y, hy, _⟩ := hg_spec (b n)
      (mem_unitLeftCut_iff.mpr ⟨hb_left.to_isUnitCompApprox.term_mem_Ico n, hb_lt n⟩)
    Part.dom_iff_mem.mpr ⟨y, hy⟩
  let a : ℕ → ℚ := fun n ↦ (g (b n)).get (hdom n)
  have ha_mem : ∀ n : ℕ, a n ∈ g (b n) := fun n ↦ Part.get_mem (hdom n)
  have ha_comp : Computable a :=
    (hg_part.comp hb_left.to_isUnitCompApprox.computable).of_eq_tot ha_mem
  have ha_Ico : ∀ n : ℕ, a n ∈ Set.Ico (0 : ℚ) 1 := fun n ↦ (hg_dom (b n) (a n) (ha_mem n)).2
  have ha_spec : ∀ n : ℕ, 0 < α - (a n : ℝ) ∧ α - (a n : ℝ) < c * (β - (b n : ℝ)) := fun n ↦ by
    obtain ⟨y, hy, h1, h2⟩ := hg_spec (b n)
      (mem_unitLeftCut_iff.mpr ⟨hb_left.to_isUnitCompApprox.term_mem_Ico n, hb_lt n⟩)
    rw [Part.mem_unique (ha_mem n) hy]
    exact ⟨h1, h2⟩
  have ha_tend : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 α) := by
    have hdiff0 : Filter.Tendsto (fun n ↦ α - (a n : ℝ)) Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n ↦ (ha_spec n).1.le) (fun n ↦ (ha_spec n).2.le)
      simpa only [sub_self, mul_zero] using
        (tendsto_const_nhds (x := c)).mul
          ((tendsto_const_nhds (x := β)).sub hb_left.to_isUnitCompApprox.tendsto)
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := α)).sub hdiff0
  have ha : IsUnitCompApprox a α := isUnitCompApprox_iff.mpr ⟨hαIco, ha_comp, ha_Ico, ha_tend⟩
  have hineq : ∀ n : ℕ, |α - (a n : ℝ)| ≤ c * (|β - (b n : ℝ)| + (2 : ℝ) ^ (-(n : ℤ))) := by
    intro n
    rw [abs_of_pos (ha_spec n).1, abs_of_pos (sub_pos.mpr (hb_lt n))]
    have hle : β - (b n : ℝ) ≤ β - (b n : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) :=
      le_add_of_nonneg_right (zpow_nonneg (by positivity) _)
    exact (ha_spec n).2.le.trans (mul_le_mul_of_nonneg_left hle hc.le)
  exact ⟨isUnitComputablyApproximable_iff.mpr ⟨a, ha⟩,
    unitS2aReducibleWith_iff.mpr ⟨a, b, ha, hb_left.to_isUnitCompApprox, hineq⟩⟩

/-- Unconditional Solovay-to-$S_{2a}$ implication on $[0, 1)$ for every strictly larger constant
$c' > c$ when $\beta > 0$ is unit-interval computably approximable. -/
theorem unitS2aReducibleWith_of_solovayReducibleWith_lt {c c' α β : ℝ}
    (hβpos : 0 < β) (hβ : IsUnitComputablyApproximable β) (hcc' : c < c')
    (hS : UnitSolovayReducibleWith c α β) :
    IsUnitComputablyApproximable α ∧ UnitS2aReducibleWith c' α β := by
  obtain ⟨r, hcr, hrc'⟩ := exists_rat_btwn hcc'
  obtain ⟨hα, hS2a⟩ := unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputableConst hβpos
    hβ (Computability.isLeftComputableReal_ratCast r) (hS.mono_const hcr.le)
  exact ⟨hα, hS2a.mono_const hrc'.le⟩

/-- Unconditional unparametrized Solovay-to-$S_{2a}$ implication on $[0, 1)$ for targets
$\beta > 0$ that are unit-interval computably approximable. -/
theorem unitS2aReducible_of_solovayReducible {α β : ℝ} (hβpos : 0 < β)
    (hβ : IsUnitComputablyApproximable β) (hS : UnitSolovayReducible α β) :
    IsUnitComputablyApproximable α ∧ UnitS2aReducible α β := by
  obtain ⟨c, hc⟩ := unitSolovayReducible_iff.mp hS
  obtain ⟨hα, hS2a⟩ := unitS2aReducibleWith_of_solovayReducibleWith_lt hβpos hβ (lt_add_one c) hc
  exact ⟨hα, unitS2aReducible_iff.mpr ⟨c + 1, hS2a⟩⟩

private lemma exists_rat_ceil_sqrt_seq {d : ℕ → ℚ} (hd_comp : Computable d)
    (hd_nonneg : ∀ n : ℕ, 0 ≤ d n)
    (hd_tend : Filter.Tendsto (fun n ↦ (d n : ℝ)) Filter.atTop (𝓝 0)) :
    ∃ r : ℕ → ℚ, Computable r ∧ (∀ n : ℕ, 0 ≤ r n) ∧
      (∀ n : ℕ, (d n : ℝ) ≤ (r n : ℝ) ^ 2) ∧
      Filter.Tendsto (fun n ↦ (r n : ℝ)) Filter.atTop (𝓝 0) := by
  have hex : ∀ n : ℕ, ∃ k : ℕ, d n * (((n + 1 : ℕ) : ℚ) ^ 2) ≤ (k : ℚ) ^ 2 := fun n ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (Max.max (1 : ℚ) (d n * (((n + 1 : ℕ) : ℚ) ^ 2)))
    have hk1 : (1 : ℚ) ≤ (k : ℚ) := ((le_max_left _ _).trans_lt hk).le
    have hdk : d n * (((n + 1 : ℕ) : ℚ) ^ 2) ≤ (k : ℚ) := ((le_max_right _ _).trans_lt hk).le
    have hk_sq : (k : ℚ) ≤ (k : ℚ) ^ 2 := by nlinarith
    exact ⟨k, hdk.trans hk_sq⟩
  let p : ℕ × ℕ → Prop := fun nk ↦ d nk.1 * (((nk.1 + 1 : ℕ) : ℚ) ^ 2) ≤ (nk.2 : ℚ) ^ 2
  have hp : ComputablePred p := by
    have hlhs : Computable fun nk : ℕ × ℕ ↦ d nk.1 * (((nk.1 + 1 : ℕ) : ℚ) ^ 2) :=
      Computability.computable_rat_mul.comp (hd_comp.comp Computable.fst)
        (Computability.computable_rat_pow.comp
          (Computability.computable_rat_ofNat.comp (Computable.succ.comp Computable.fst))
          (Computable.const 2))
    have hrhs : Computable fun nk : ℕ × ℕ ↦ (nk.2 : ℚ) ^ 2 :=
      Computability.computable_rat_pow.comp
        (Computability.computable_rat_ofNat.comp Computable.snd) (Computable.const 2)
    exact ComputablePred.computable_of_manyOneReducible
      ⟨fun nk ↦ (d nk.1 * (((nk.1 + 1 : ℕ) : ℚ) ^ 2), (nk.2 : ℚ) ^ 2), hlhs.pair hrhs,
        fun _ ↦ Iff.rfl⟩ Computability.computablePred_rat_le
  let kSeq : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  have hk_comp : Computable kSeq := Computable.find hp hex
  let r : ℕ → ℚ := fun n ↦ (kSeq n : ℚ) / ((n + 1 : ℕ) : ℚ)
  have hr_comp : Computable r :=
    Computability.computable_rat_div.comp (Computability.computable_rat_ofNat.comp hk_comp)
      (Computability.computable_rat_ofNat.comp (Computable.succ.comp Computable.id))
  have hr_nonneg : ∀ n : ℕ, 0 ≤ r n := fun n ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr_sq : ∀ n : ℕ, (d n : ℝ) ≤ (r n : ℝ) ^ 2 := fun n ↦ by
    have hspec : d n * (((n + 1 : ℕ) : ℚ) ^ 2) ≤ (kSeq n : ℚ) ^ 2 := Nat.find_spec (hex n)
    have hspecR : (d n : ℝ) * (((n : ℝ) + 1) ^ 2) ≤ (kSeq n : ℝ) ^ 2 := by
      exact_mod_cast hspec
    have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have hdiv : (d n : ℝ) ≤ ((kSeq n : ℝ) ^ 2) / ((n : ℝ) + 1) ^ 2 :=
      (le_div_iff₀ hden_pos).mpr hspecR
    refine hdiv.trans_eq ?_
    dsimp only [r]
    push_cast
    rw [div_pow]
  have hr_tend : Filter.Tendsto (fun n ↦ (r n : ℝ)) Filter.atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hd_tend ((ε / 2) ^ 2) (sq_pos_of_pos hε2)
    have h1n : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp h1n (ε / 2) hε2
    refine ⟨Max.max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : (d n : ℝ) < (ε / 2) ^ 2 := by
      have hdist := hN₁ n ((le_max_left N₁ N₂).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Rat.cast_nonneg.mpr (hd_nonneg n))] at hdist
      exact hdist
    have hn2 : (1 : ℝ) / ((n : ℝ) + 1) < ε / 2 := by
      have hdist := hN₂ n ((le_max_right N₁ N₂).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist
    have hr0 : 0 ≤ (r n : ℝ) := Rat.cast_nonneg.mpr (hr_nonneg n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    rcases eq_or_ne (kSeq n) 0 with hk0 | hk_ne
    · simp only [r, hk0, Nat.cast_zero, zero_div, Rat.cast_zero]
      exact hε
    · have hk_pos : 0 < kSeq n := Nat.pos_of_ne_zero hk_ne
      have hmin := Nat.find_min (hex n) (Nat.pred_lt hk_ne)
      have hltQ : ((kSeq n - 1 : ℕ) : ℚ) ^ 2 < d n * (((n + 1 : ℕ) : ℚ) ^ 2) :=
        not_le.mp hmin
      have hltR : ((kSeq n - 1 : ℕ) : ℝ) ^ 2 < (d n : ℝ) * ((n : ℝ) + 1) ^ 2 := by
        exact_mod_cast hltQ
      have hsq_lt : ((kSeq n - 1 : ℕ) : ℝ) ^ 2 < ((ε / 2) * ((n : ℝ) + 1)) ^ 2 := by
        calc ((kSeq n - 1 : ℕ) : ℝ) ^ 2
            < (d n : ℝ) * ((n : ℝ) + 1) ^ 2 := hltR
          _ < ((ε / 2) ^ 2) * ((n : ℝ) + 1) ^ 2 :=
            mul_lt_mul_of_pos_right hn1 (by positivity)
          _ = ((ε / 2) * ((n : ℝ) + 1)) ^ 2 := by ring
      have hk1_lt : ((kSeq n - 1 : ℕ) : ℝ) < (ε / 2) * ((n : ℝ) + 1) :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
      have hk_eq : (kSeq n : ℝ) = ((kSeq n - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hk_pos).symm
      have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc (r n : ℝ) = (kSeq n : ℝ) / ((n : ℝ) + 1) := by dsimp only [r]; push_cast; rfl
        _ = ((kSeq n - 1 : ℕ) : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
          rw [hk_eq, add_div]
        _ < ((ε / 2) * ((n : ℝ) + 1)) / ((n : ℝ) + 1) + ε / 2 :=
          add_lt_add (div_lt_div_of_pos_right hk1_lt hden_pos) hn2
        _ = ε := by
          rw [mul_div_cancel_right₀ _ hden_pos.ne']
          ring
  exact ⟨r, hr_comp, hr_nonneg, hr_sq, hr_tend⟩

private lemma isLeftComputableReal_of_unitS2a_sq_two_mul {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hS2a : UnitS2aReducibleWith (2 * β) (β ^ 2) β) :
    Computability.IsLeftComputableReal β := by
  obtain ⟨a, b, ha, hb, hle⟩ := unitS2aReducibleWith_iff.mp hS2a
  let d : ℕ → ℚ := fun n ↦ Max.max 0 (b n ^ 2 - a n) + 2 * (2⁻¹ : ℚ) ^ n
  have hd_comp : Computable d :=
    Computability.computable_rat_add.comp
      (computable_rat_max'.comp (Computable.const 0)
        (Computability.computable_rat_sub.comp
          (Computability.computable_rat_pow.comp hb.computable (Computable.const 2))
          ha.computable))
      (Computability.computable_rat_mul.comp (Computable.const 2)
        (Computability.computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.id))
  have hd_nonneg : ∀ n : ℕ, 0 ≤ d n := fun n ↦
    add_nonneg (le_max_left 0 _) (mul_nonneg (by norm_num) (by positivity))
  have hd_tend : Filter.Tendsto (fun n ↦ (d n : ℝ)) Filter.atTop (𝓝 0) := by
    have hsub : Filter.Tendsto (fun n ↦ ((b n ^ 2 - a n : ℚ) : ℝ)) Filter.atTop (𝓝 0) := by
      have ht := (hb.tendsto.pow 2).sub ha.tendsto
      rw [sub_self] at ht
      refine ht.congr fun n ↦ ?_
      push_cast; rfl
    have hmax : Filter.Tendsto (fun n ↦ ((Max.max 0 (b n ^ 2 - a n) : ℚ) : ℝ))
        Filter.atTop (𝓝 0) := by
      have ht := (tendsto_const_nhds (x := (0 : ℝ))).max hsub
      rw [max_self] at ht
      refine ht.congr fun n ↦ ?_
      push_cast; rfl
    have hpow : Filter.Tendsto (fun n ↦ ((2 * (2⁻¹ : ℚ) ^ n : ℚ) : ℝ)) Filter.atTop (𝓝 0) := by
      have ht := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num))
      rw [mul_zero] at ht
      refine ht.congr fun n ↦ ?_
      push_cast; rfl
    have ht := hmax.add hpow
    rw [add_zero] at ht
    refine ht.congr fun n ↦ ?_
    dsimp only [d]; push_cast; rfl
  obtain ⟨r, hr_comp, hr_nonneg, hr_sq, hr_tend⟩ :=
    exists_rat_ceil_sqrt_seq hd_comp hd_nonneg hd_tend
  let l : ℕ → ℚ := fun n ↦ b n - r n
  have hl_comp : Computable l := Computability.computable_rat_sub.comp hb.computable hr_comp
  have hl_le : ∀ n : ℕ, (l n : ℝ) ≤ β := fun n ↦ by
    dsimp only [l]
    rw [Rat.cast_sub]
    rcases le_or_gt (b n : ℝ) β with hbn | hbn
    · linarith [Rat.cast_nonneg (K := ℝ).mpr (hr_nonneg n)]
    · set δ : ℝ := (b n : ℝ) - β
      have h1 : (a n : ℝ) - β ^ 2 ≤ (2 * β) * (δ + (2 : ℝ) ^ (-(n : ℤ))) := by
        have habs := hle n
        rw [abs_of_neg (sub_neg.mpr hbn), neg_sub] at habs
        rw [abs_sub_comm] at habs
        exact (le_abs_self _).trans habs
      have hid : δ ^ 2 = ((a n : ℝ) - β ^ 2) - (2 * β) * δ + ((b n : ℝ) ^ 2 - (a n : ℝ)) := by
        dsimp only [δ]; ring
      have h2β : 2 * β * (2 : ℝ) ^ (-(n : ℤ)) ≤ 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
        have h2pow : 0 ≤ (2 : ℝ) ^ (-(n : ℤ)) := zpow_nonneg (by positivity) _
        nlinarith [hβ.2]
      have hδ_sq : δ ^ 2 ≤ (r n : ℝ) ^ 2 := by
        have hd_cast : (d n : ℝ) =
            Max.max 0 ((b n : ℝ) ^ 2 - (a n : ℝ)) + 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
          dsimp only [d]
          push_cast
          rw [zpow_neg, zpow_natCast, inv_pow]
        have hstep : δ ^ 2 ≤ (d n : ℝ) := by
          rw [hd_cast]
          linarith [le_max_right (0 : ℝ) ((b n : ℝ) ^ 2 - (a n : ℝ)), hid, h1, h2β]
        exact hstep.trans (hr_sq n)
      have hδ_le : δ ≤ (r n : ℝ) :=
        le_of_pow_le_pow_left₀ (by norm_num) (Rat.cast_nonneg.mpr (hr_nonneg n)) hδ_sq
      dsimp only [δ] at hδ_le
      linarith
  have hl_tend : Filter.Tendsto (fun n ↦ (l n : ℝ)) Filter.atTop (𝓝 β) := by
    have ht := hb.tendsto.sub hr_tend
    rw [sub_zero] at ht
    refine ht.congr fun n ↦ ?_
    dsimp only [l]; rw [Rat.cast_sub]
  refine Computability.isLeftComputableReal_iff.mpr
    ⟨ratRunningMax l, computable_ratRunningMax hl_comp, monotone_ratRunningMax l, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl_tend tendsto_const_nhds
    (fun n ↦ Rat.cast_le.mpr (le_ratRunningMax l n))
    (ratRunningMax_le_of_forall_le hl_le)

/-- Counterexample showing that exact Solovay-constant preservation in `UnitS2aReducibleWith` fails
for general c.a. targets $\beta > 0$ when the Solovay constant $c$ is not left-computable: taking
$\beta = 3/4 - \tau/4$ (right-c.e., not left-c.e.), $\alpha = \beta^2$, and $c = 2\beta$ gives
$\alpha \le_{\mathrm{S}}^c \beta$ while $\alpha \not\le_{S_{2a}}^c \beta$. -/
theorem the_theorem_exact_const_counterexample :
    ∃ α β c : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < β ∧
      IsUnitComputablyApproximable β ∧ UnitSolovayReducibleWith c α β ∧
      ¬ UnitS2aReducibleWith c α β := by
  obtain ⟨τ, hτ0, hτ_half, hτL, hτ_notR⟩ :=
    exists_isUnitLeftComputable_and_not_isUnitRightComputable
  let β : ℝ := 3 / 4 - (1 / 4) * τ
  let α : ℝ := β ^ 2
  let c : ℝ := 2 * β
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
  have hβ_Ico : β ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ_Ioo.1.le, hβ_Ioo.2⟩
  have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨sq_nonneg β, by nlinarith [hβ_Ioo.1, hβ_Ioo.2]⟩
  have hβ_CA : IsUnitComputablyApproximable β := by
    obtain ⟨u, hu⟩ := isUnitLeftComputable_iff.mp hτL
    let b₀ : ℕ → ℚ := fun n ↦ (3 / 4 : ℚ) - (1 / 4 : ℚ) * u n
    have hb₀_comp : Computable b₀ :=
      Computability.computable_rat_sub.comp (Computable.const (3 / 4 : ℚ))
        (Computability.computable_rat_mul.comp (Computable.const (1 / 4 : ℚ))
          hu.to_isUnitCompApprox.computable)
    have hb₀_mem : ∀ n : ℕ, b₀ n ∈ Set.Ico (0 : ℚ) 1 := fun n ↦ by
      have hu0 : 0 ≤ u n := (hu.to_isUnitCompApprox.term_mem_Ico n).1
      have hu1 : u n < 1 := (hu.to_isUnitCompApprox.term_mem_Ico n).2
      exact ⟨by dsimp [b₀]; linarith, by dsimp [b₀]; linarith⟩
    have hb₀_tend : Filter.Tendsto (fun n ↦ (b₀ n : ℝ)) Filter.atTop (𝓝 β) := by
      have ht := (tendsto_const_nhds (x := (3 / 4 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hu.to_isUnitCompApprox.tendsto)
      simpa only [b₀, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
        using ht
    exact isUnitComputablyApproximable_iff.mpr
      ⟨b₀, isUnitCompApprox_iff.mpr ⟨hβ_Ico, hb₀_comp, hb₀_mem, hb₀_tend⟩⟩
  have hβ_not_left : ¬ Computability.IsLeftComputableReal β := by
    intro hβL
    have h4β : Computability.IsLeftComputableReal (4 * β) :=
      (Computability.isLeftComputableReal_ratCast 4).mul_of_nonneg hβL (by norm_num)
        hβ_Ioo.1.le
    have hnegτ : -τ = 4 * β + ((-3 : ℚ) : ℝ) := by dsimp [β]; push_cast; ring
    have hLnegτ : Computability.IsLeftComputableReal (-τ) :=
      hnegτ ▸ h4β.add (Computability.isLeftComputableReal_ratCast (-3 : ℚ))
    have hRτ : Computability.IsRightComputableReal τ :=
      Computability.isLeftComputableReal_neg_iff.mp hLnegτ
    exact hτ_notR (isUnitRightComputable_iff_mem_Ico.mpr ⟨hτL.mem_Ico, hRτ⟩)
  refine ⟨α, β, c, hα_Ico, hβ_Ico, hβ_Ioo.1, hβ_CA,
    unitSolovayReducibleWith_sq hβ_Ioo le_rfl, fun hS2a ↦ ?_⟩
  exact hβ_not_left (isLeftComputableReal_of_unitS2a_sq_two_mul hβ_Ioo hS2a)

/-- Boundary counterexample at $\beta = 0$: $\alpha \le_{\mathrm{S}}^c 0$ holds vacuously for every
$\alpha \in [0, 1)$, including non-c.a. reals. -/
theorem the_theorem_fails_at_zero :
    ∃ α β c : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧
      IsUnitComputablyApproximable β ∧ UnitSolovayReducibleWith c α β ∧
      ¬ IsUnitComputablyApproximable α := by
  obtain ⟨α, hα, hnotCA⟩ := exists_not_isUnitComputablyApproximable
  refine ⟨α, 0, 1, hα, ⟨le_rfl, zero_lt_one⟩, ?_, solovayReducible_zero_of_mem_Ico α hα 1, hnotCA⟩
  simpa only [Rat.cast_zero] using isUnitComputablyApproximable_ratCast ⟨le_rfl, zero_lt_one⟩

end SolovayImpliesS2a

/-! ### Strict separation of $S_{2a}$-reducibility from Solovay reducibility -/

section StrictSeparation

/-- For every unit-interval left-c.e. real $\alpha$ that is not right-c.e., $1 - \alpha$ lies in
$[0, 1)$, is $S_{2a}$-reducible to $\alpha$ with constant $1$, and is not Solovay reducible to
$\alpha$. -/
theorem unitS2a_and_not_solovay_complement {α : ℝ} (hα : IsUnitLeftComputable α)
    (hnotR : ¬ IsUnitRightComputable α) :
    1 - α ∈ Set.Ico (0 : ℝ) 1 ∧ UnitS2aReducibleWith 1 (1 - α) α ∧
      UnitS2aReducible (1 - α) α ∧ ¬ UnitSolovayReducible (1 - α) α := by
  have hα_ne0 : α ≠ 0 := fun h0 ↦ hnotR <| by
    simpa only [← h0, Rat.cast_zero] using isUnitRightComputable_ratCast ⟨le_rfl, zero_lt_one⟩
  have hα_pos : 0 < α := lt_of_le_of_ne hα.mem_Ico.1 hα_ne0.symm
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα.mem_Ico.2⟩
  have h1α_Ico : 1 - α ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hα_Ioo.2.le, by linarith⟩
  obtain ⟨a, ha⟩ := isUnitLeftComputable_iff.mp hα
  obtain ⟨N, hN⟩ := isUnitRightCompApprox_one_sub_shift hα_Ioo ha
  let b' : ℕ → ℚ := fun n ↦ a (n + N)
  have hb' : IsUnitCompApprox b' α :=
    isUnitCompApprox_iff.mpr ⟨hα.mem_Ico,
      ha.to_isUnitCompApprox.computable.comp (computable_nat_add_const' N),
      fun n ↦ ha.to_isUnitCompApprox.term_mem_Ico (n + N),
      ha.to_isUnitCompApprox.tendsto.comp (Filter.tendsto_add_atTop_nat N)⟩
  have hS2a_with : UnitS2aReducibleWith 1 (1 - α) α := by
    refine unitS2aReducibleWith_iff.mpr
      ⟨fun n ↦ 1 - a (n + N), b', hN.to_isUnitCompApprox, hb', fun n ↦ ?_⟩
    rw [one_mul, Rat.cast_sub, Rat.cast_one]
    have heq : |(1 - α) - (1 - (a (n + N) : ℝ))| = |α - (b' n : ℝ)| := by
      have hsub : 1 - α - (1 - (a (n + N) : ℝ)) = -(α - (a (n + N) : ℝ)) := by ring
      dsimp only [b']
      rw [hsub, abs_neg]
    rw [heq]
    exact le_add_of_nonneg_right (zpow_nonneg (by positivity) _)
  refine ⟨h1α_Ico, hS2a_with, unitS2aReducible_iff.mpr ⟨1, hS2a_with⟩, fun hS ↦ ?_⟩
  exact hnotR ((isUnitLeftComputable_one_sub_iff hα_Ioo).mp
    (unitLeftComputable_of_solovayReducible hα_pos (isUnitLeftComputable_iff.mpr ⟨a, ha⟩) hS))

/-- Strict separation of unit-interval $S_{2a}$-reducibility from unit-interval Solovay
reducibility, witnessed by Turing's halting ternary real and its complement. -/
theorem exists_unit_s2a_and_not_solovay :
    ∃ α β : ℝ, IsUnitComputablyApproximable α ∧ IsUnitComputablyApproximable β ∧
      UnitS2aReducibleWith 1 α β ∧ ¬ UnitSolovayReducible α β := by
  obtain ⟨τ, _, _, hτL, hτ_notR⟩ := exists_isUnitLeftComputable_and_not_isUnitRightComputable
  obtain ⟨_, hS2a, _, hnotS⟩ := unitS2a_and_not_solovay_complement hτL hτ_notR
  exact ⟨1 - τ, τ, hS2a.isUnitComputablyApproximable_left, hτL.isUnitComputablyApproximable,
    hS2a, hnotS⟩

/-- Intended-domain non-vacuity check instantiating
`unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputableConst` on a strictly positive
non-computable left-c.e. real $\beta = \tau \in (0, 1/2]$, $\alpha = \tau^2$, and $c = 2$. -/
theorem exists_strictly_positive_solovay_s2a_witness :
    ∃ α β c : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < c ∧
      IsUnitLeftComputable β ∧ ¬ IsUnitRightComputable β ∧
      UnitSolovayReducibleWith c α β ∧ UnitS2aReducibleWith c α β := by
  obtain ⟨τ, hτ0, hτ_half, hτL, hτ_notR⟩ :=
    exists_isUnitLeftComputable_and_not_isUnitRightComputable
  have hτ_Ioo : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ0, hτ_half.trans_lt (by norm_num)⟩
  have hτ2_Ioo : τ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hτ0, by nlinarith [hτ0, hτ_half]⟩
  have hS : UnitSolovayReducibleWith 2 (τ ^ 2) τ :=
    unitSolovayReducibleWith_sq hτ_Ioo (by linarith [hτ_half])
  have hc_left : Computability.IsLeftComputableReal (2 : ℝ) := by
    simpa only [Rat.cast_ofNat] using Computability.isLeftComputableReal_ratCast 2
  have hS2a : UnitS2aReducibleWith 2 (τ ^ 2) τ :=
    (unitS2aReducibleWith_of_solovayReducibleWith_of_leftComputableConst hτ0
      hτL.isUnitComputablyApproximable hc_left hS).2
  exact ⟨τ ^ 2, τ, 2, hτ2_Ioo, hτ_Ioo, by norm_num, hτL, hτ_notR, hS, hS2a⟩

end StrictSeparation

end Papers.arxiv_2408_04074
