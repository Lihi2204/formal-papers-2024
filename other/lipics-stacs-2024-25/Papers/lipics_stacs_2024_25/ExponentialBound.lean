module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tameem Choudhury and Karteek Sreenivasaiah,
   "Depth-3 Circuit Lower Bounds for $k$-OV", lipics-stacs-2024-25, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2024.25. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2024_25.Prelims
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Depth-3 Lower Bounds for $k$-OV for Large $d$

This module formalizes Section 4 of "Depth-3 Circuit Lower Bounds for $k$-OV"
(`lipics-stacs-2024-25`), proving Proposition 27 unconditionally and deriving Theorem 28 and
Theorem 3:

* **Proposition 27 (`orAndOr_iteratedInt_hjp_lowerBound`):** Every $\Sigma_3$
  ($\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$) circuit computing the iterated intersection
  function $S_{n,d}$ has size at least $\min\{2^\ell, (d / \ell)^n\}$ for every
  $\ell \in \mathbb{N}$ (and in fact $\max(\text{bottomCount}, \text{topFanIn})$ satisfies the
  same bound). Also provided for `AltFormula n 3` (`altFormula_iteratedInt_hjp_lowerBound`).
* **Theorem 28 (`orAndOr_twoInt_exp_lowerBound`):** Every $\Sigma_3$ circuit computing
  $2\text{-}\mathrm{Int}_{n,d}$ ($n \ge 1, d \ge 1$) has size at least
  $\min\{2^\ell, (d / (n \ell))^n\}$ for every $\ell \in \mathbb{N}$, proved via an explicit
  projection reduction from $S_{n, \lfloor d / n \rfloor}$ to $2\text{-}\mathrm{Int}_{n,d}$.
* **Theorem 3 (`andOrAnd_twoOV_exp_lowerBound`, `andOrAnd_twoOV_two_pow_n_lowerBound`,
  `andOrAnd_kOV_two_pow_n_lowerBound`):** Every $\Pi_3$ ($\mathrm{AND} \circ \mathrm{OR} \circ
  \mathrm{AND}$) circuit computing $k\text{-}\mathrm{OV}_{n,d}$ ($k \ge 2$) when $d \ge 2 n^2$
  has size at least $2^n$ (and more generally $\ge \min\{2^\ell, (d / (n \ell))^n\}$).
-/

public section

namespace Papers.lipics_stacs_2024_25

open Finset

/-! ### Proposition 27: Unconditional Håstad–Jukna–Pudlák Lower Bound for $S_{n,d}$ -/

section Prop27

/-- The base `0`-input $y_z$ of $S_{n,d}$ induced by $z : \mathrm{Fin}\,n \times \mathrm{Fin}\,d
\to \mathrm{Bool}$: at each $(i, j)$, `a_{i,j} = z(i, j)` and `b_{i,j} = !z(i, j)`. -/
private def hjpBaseInput {n d : ℕ} (z : Fin n × Fin d → Bool) : TwoOVVar n d → Bool
  | (false, i, j) => z (i, j)
  | (true, i, j) => !(z (i, j))

/-- The `1`-input slice element $x_{z,f}$ for $f : \mathrm{Fin}\,n \to \mathrm{Fin}\,d$: agrees with
`hjpBaseInput z` except that `(a_{i, f i}, b_{i, f i}) = (true, true)` for every `i`. -/
private def hjpSliceInput {n d : ℕ} (z : Fin n × Fin d → Bool) (f : Fin n → Fin d) :
    TwoOVVar n d → Bool
  | (b, i, j) => if j = f i then true else hjpBaseInput z (b, i, j)

private theorem hjpBaseInput_le_hjpSliceInput {n d : ℕ} (z : Fin n × Fin d → Bool)
    (f : Fin n → Fin d) : hjpBaseInput z ≤ hjpSliceInput z f := by
  rintro ⟨b, i, j⟩
  dsimp [hjpSliceInput]
  split_ifs
  · exact Bool.le_true _
  · exact le_rfl

private theorem iteratedInt_hjpSliceInput {n d : ℕ} (z : Fin n × Fin d → Bool)
    (f : Fin n → Fin d) : iteratedInt n d (hjpSliceInput z f) = true := by
  rw [iteratedInt_eq_true_iff]
  intro i
  exact ⟨f i, by simp [hjpSliceInput]⟩

/-- Set of positive variables occurring in a clause `c : Clause V`. -/
private def clausePosVars {V : Type*} [DecidableEq V] (c : Cslib.Logic.PL.Clause V) : Finset V :=
  ((c.filter fun l => l.2).map Prod.fst).toFinset

private theorem mem_clausePosVars_iff {V : Type*} [DecidableEq V]
    {c : Cslib.Logic.PL.Clause V} {v : V} :
    v ∈ clausePosVars c ↔ (v, true) ∈ c := by
  simp only [clausePosVars, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨v', b⟩, ⟨hmem, hb⟩, rfl⟩
    have hb' : b = true := hb
    subst hb'
    exact hmem
  · intro hmem
    exact ⟨(v, true), ⟨hmem, rfl⟩, rfl⟩

/-- If `baseInput z` satisfies some positive literal of `c`, then any `y ≥ hjpBaseInput z`
satisfies `c`. -/
private theorem clause_eval_of_ge_base {n d : ℕ} {c : Cslib.Logic.PL.Clause (TwoOVVar n d)}
    {z : Fin n × Fin d → Bool} {y : TwoOVVar n d → Bool}
    (hle : hjpBaseInput z ≤ y) (hsat : ∃ v ∈ clausePosVars c, hjpBaseInput z v = true) :
    c.eval y = true := by
  obtain ⟨v, hv, hvtrue⟩ := hsat
  rw [Cslib.Logic.PL.Clause.eval_eq_true_iff]
  refine ⟨(v, true), (mem_clausePosVars_iff).mp hv, ?_⟩
  have h1 := hle v
  rw [hvtrue] at h1
  exact Bool.eq_true_of_true_le h1

/-- Count of `z : Fin n × Fin d → Bool` falsifying all positive literals of `c` on
`hjpBaseInput z` is at most `2 ^ (n * d - ℓ)` whenever `ℓ ≤ (clausePosVars c).card` and
`ℓ ≤ n * d`. -/
private theorem card_badZ_le {n d ℓ : ℕ}
    (c : Cslib.Logic.PL.Clause (TwoOVVar n d)) (hc : ℓ ≤ (clausePosVars c).card) :
    (Finset.univ.filter fun z : Fin n × Fin d → Bool =>
      ∀ v ∈ clausePosVars c, hjpBaseInput z v = false).card ≤ 2 ^ (n * d - ℓ) := by
  classical
  let badZ := Finset.univ.filter fun z : Fin n × Fin d → Bool =>
    ∀ v ∈ clausePosVars c, hjpBaseInput z v = false
  by_cases hcomp : ∃ p : Fin n × Fin d,
      (false, p) ∈ clausePosVars c ∧ (true, p) ∈ clausePosVars c
  · obtain ⟨p, hf, ht⟩ := hcomp
    have hempty : badZ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have h1 := (Finset.mem_filter.mp hz).2 (false, p) hf
      have h2 := (Finset.mem_filter.mp hz).2 (true, p) ht
      simp only [hjpBaseInput] at h1 h2
      rw [h1] at h2
      cases h2
    change badZ.card ≤ _
    rw [hempty]
    simp
  · push Not at hcomp
    let S : Finset (Fin n × Fin d) := (clausePosVars c).image Prod.snd
    have hinj : Set.InjOn (Prod.snd : TwoOVVar n d → Fin n × Fin d) (clausePosVars c : Set _) := by
      rintro ⟨b₁, p₁⟩ h1 ⟨b₂, p₂⟩ h2 hp
      dsimp at hp
      subst hp
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (hcomp p₁ h1 h2)
      · exact False.elim (hcomp p₁ h2 h1)
      · rfl
    have hScard : ℓ ≤ S.card := by
      have heq : S.card = (clausePosVars c).card := Finset.card_image_of_injOn hinj
      omega
    -- Restrict each `z ∈ badZ` to coordinates outside `S`.
    let Comp := {p : Fin n × Fin d // p ∉ S}
    let restrictZ (z : Fin n × Fin d → Bool) : Comp → Bool := fun p => z p.1
    have hrest_inj : Set.InjOn restrictZ (badZ : Set _) := by
      intro z₁ hz₁ z₂ hz₂ heq
      funext p
      by_cases hpS : p ∈ S
      · obtain ⟨⟨b, q⟩, hqb, hqp⟩ := Finset.mem_image.mp hpS
        dsimp at hqp
        subst hqp
        have hz1v := (Finset.mem_filter.mp hz₁).2 (b, q) hqb
        have hz2v := (Finset.mem_filter.mp hz₂).2 (b, q) hqb
        cases b
        · simp only [hjpBaseInput] at hz1v hz2v
          exact hz1v.trans hz2v.symm
        · simp only [hjpBaseInput, Bool.not_eq_false'] at hz1v hz2v
          exact hz1v.trans hz2v.symm
      · exact congrFun heq ⟨p, hpS⟩
    have hcomp_card : Fintype.card Comp = n * d - S.card := by
      have hpart := Fintype.card_subtype_compl (fun p : Fin n × Fin d => p ∈ S)
      have hS_sub : Fintype.card {p : Fin n × Fin d // p ∈ S} = S.card := Fintype.card_coe S
      have hnd : Fintype.card (Fin n × Fin d) = n * d := by simp
      exact hpart.trans (by rw [hS_sub, hnd])
    calc badZ.card
        = (badZ.image restrictZ).card := (Finset.card_image_of_injOn hrest_inj).symm
      _ ≤ (Finset.univ : Finset (Comp → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ (Fintype.card Comp) := by simp
      _ = 2 ^ (n * d - S.card) := by rw [hcomp_card]
      _ ≤ 2 ^ (n * d - ℓ) := Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hScard _)

/-- Existence of a good assignment `z₀ : Fin n × Fin d → Bool` whenever `C.bottomCount < 2 ^ ℓ`
and `ℓ ≤ n * d`: for every heavy clause (`ℓ ≤ (clausePosVars c).card`), `hjpBaseInput z₀`
already satisfies at least one positive literal of `c`. -/
private theorem exists_goodZ_of_bottomCount_lt {n d ℓ : ℕ} (hℓ : ℓ ≤ n * d)
    (C : OrAndOrCircuit (TwoOVVar n d)) (hlt : C.bottomCount < 2 ^ ℓ) :
    ∃ z : Fin n × Fin d → Bool, ∀ c ∈ C.bottom, ℓ ≤ (clausePosVars c).card →
      ∃ v ∈ clausePosVars c, hjpBaseInput z v = true := by
  classical
  let heavy : List (Cslib.Logic.PL.Clause (TwoOVVar n d)) :=
    C.bottom.filter fun c => decide (ℓ ≤ (clausePosVars c).card)
  let badUnion : Finset (Fin n × Fin d → Bool) :=
    heavy.toFinset.biUnion fun c =>
      Finset.univ.filter fun z => ∀ v ∈ clausePosVars c, hjpBaseInput z v = false
  have hbad_card : badUnion.card < 2 ^ (n * d) := by
    calc badUnion.card
        ≤ ∑ c ∈ heavy.toFinset,
            (Finset.univ.filter fun z : Fin n × Fin d → Bool =>
              ∀ v ∈ clausePosVars c, hjpBaseInput z v = false).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ heavy.toFinset, 2 ^ (n * d - ℓ) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hmem : c ∈ heavy := List.mem_toFinset.mp hc
          have hhc : ℓ ≤ (clausePosVars c).card := by
            simpa [heavy] using (List.mem_filter.mp hmem).2
          exact card_badZ_le c hhc
      _ = heavy.toFinset.card * 2 ^ (n * d - ℓ) := by simp
      _ ≤ C.bottomCount * 2 ^ (n * d - ℓ) := by
          refine Nat.mul_le_mul_right _ ?_
          exact (List.toFinset_card_le heavy).trans (List.length_filter_le _ _)
      _ < 2 ^ ℓ * 2 ^ (n * d - ℓ) := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 2 ^ (ℓ + (n * d - ℓ)) := (pow_add 2 ℓ (n * d - ℓ)).symm
      _ = 2 ^ (n * d) := by congr 1; omega
  have htot : (Finset.univ : Finset (Fin n × Fin d → Bool)).card = 2 ^ (n * d) := by
    simp
  have hdiff : (Finset.univ \ badUnion).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨z, hz⟩ := hdiff
  have hznot : z ∉ badUnion := (Finset.mem_sdiff.mp hz).2
  refine ⟨z, fun c hc hhc => ?_⟩
  by_contra hno
  push Not at hno
  apply hznot
  refine Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr ?_,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => Bool.eq_false_of_not_eq_true (hno v hv)⟩⟩
  exact List.mem_filter.mpr ⟨hc, decide_eq_true hhc⟩

/-- Inductive bound for a middle AND gate `m ∈ C.middle` under `z`: restricting `k = n - R.card`
free rows leaves at most `(ℓ - 1) ^ (n - R.card)` satisfying functions `f : Fin n → Fin d`. -/
private theorem card_middle_slice_le_aux {n d ℓ : ℕ}
    (C : OrAndOrCircuit (TwoOVVar n d))
    (heval : ∀ x, C.eval x = iteratedInt n d x)
    (z : Fin n × Fin d → Bool)
    (hz : ∀ c ∈ C.bottom, ℓ ≤ (clausePosVars c).card →
      ∃ v ∈ clausePosVars c, hjpBaseInput z v = true)
    (m : List (Fin C.bottom.length)) (hm : m ∈ C.middle) :
    ∀ k : ℕ, ∀ (R : Finset (Fin n)) (φ : Fin n → Fin d),
      n - R.card = k →
      (Finset.univ.filter fun f : Fin n → Fin d =>
        (∀ i ∈ R, f i = φ i) ∧ C.evalMiddle m (hjpSliceInput z f) = true).card ≤
      (ℓ - 1) ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro R φ hk0
    have hR : R = Finset.univ := by
      have hle : R.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ R
      have huc : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
      rw [huc] at hle
      have hcard : R.card = Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        omega
      exact Finset.eq_univ_of_card R hcard
    subst hR
    have hsub : (Finset.univ.filter fun f : Fin n → Fin d =>
        (∀ i ∈ (Finset.univ : Finset (Fin n)), f i = φ i) ∧
        C.evalMiddle m (hjpSliceInput z f) = true) ⊆ {φ} := by
      intro f hf
      rw [Finset.mem_singleton]
      funext i
      exact (Finset.mem_filter.mp hf).2.1 i (Finset.mem_univ i)
    calc (Finset.univ.filter _).card ≤ ({φ} : Finset (Fin n → Fin d)).card :=
          Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton φ
      _ = (ℓ - 1) ^ 0 := (pow_zero _).symm
  | succ k' ih =>
    intro R φ hRcard
    have hlt : R.card < n := by omega
    have hex_out : ∃ i₀ : Fin n, i₀ ∉ R := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ R := fun i _ => hall i
      have hle : n ≤ R.card := by simpa using Finset.card_le_card hsub
      omega
    obtain ⟨i₀, hi₀⟩ := hex_out
    -- Define the partial input `y₀`: fixed to `φ i` on `R`, and equal to `hjpBaseInput z` outside
    -- `R`.
    let y₀ : TwoOVVar n d → Bool := fun (b, i, j) =>
      if i ∈ R then (if j = φ i then true else hjpBaseInput z (b, i, j))
      else hjpBaseInput z (b, i, j)
    have hy₀_ge : hjpBaseInput z ≤ y₀ := by
      rintro ⟨b, i, j⟩
      dsimp only [y₀]
      split_ifs
      · exact Bool.le_true _
      · exact le_rfl
      · exact le_rfl
    have hy₀_int : iteratedInt n d y₀ = false := by
      rw [Bool.eq_false_iff, ne_eq, iteratedInt_eq_true_iff]
      intro htrue
      obtain ⟨j, hjf, hjt⟩ := htrue i₀
      simp only [y₀, hi₀, ↓reduceIte, hjpBaseInput] at hjf hjt
      rw [hjf] at hjt
      cases hjt
    have hy₀_eval : C.eval y₀ = false := (heval y₀).trans hy₀_int
    have hm_y₀ : C.evalMiddle m y₀ = false := by
      by_contra hm_ne
      have hm_t : C.evalMiddle m y₀ = true := Bool.eq_true_of_not_eq_false hm_ne
      have hc_t : C.eval y₀ = true := (OrAndOrCircuit.eval_eq_true_iff C y₀).mpr ⟨m, hm, hm_t⟩
      rw [hy₀_eval] at hc_t
      cases hc_t
    have hex_c : ∃ idx ∈ m, (C.bottom.get idx).eval y₀ = false := by
      by_contra hall
      push Not at hall
      have hm_t : C.evalMiddle m y₀ = true := by
        rw [OrAndOrCircuit.evalMiddle_eq_true_iff]
        intro idx hidx
        exact Bool.eq_true_of_not_eq_false (hall idx hidx)
      rw [hm_y₀] at hm_t
      cases hm_t
    obtain ⟨idx, hidx_m, hc_false⟩ := hex_c
    let c := C.bottom.get idx
    have hc_small : (clausePosVars c).card ≤ ℓ - 1 := by
      by_contra hbig
      push Not at hbig
      have hℓc : ℓ ≤ (clausePosVars c).card := by omega
      have hsat := hz c (List.get_mem _ idx) hℓc
      have hctrue := clause_eval_of_ge_base hy₀_ge hsat
      rw [hc_false] at hctrue
      cases hctrue
    let S_pair : Finset (Fin n × Fin d) :=
      ((clausePosVars c).image Prod.snd).filter fun p => p.1 ∉ R
    let branch (p : Fin n × Fin d) : Finset (Fin n → Fin d) :=
      Finset.univ.filter fun f : Fin n → Fin d =>
        (∀ i ∈ insert p.1 R, f i = Function.update φ p.1 p.2 i) ∧
        C.evalMiddle m (hjpSliceInput z f) = true
    have hcover_F : (Finset.univ.filter fun f : Fin n → Fin d =>
        (∀ i ∈ R, f i = φ i) ∧ C.evalMiddle m (hjpSliceInput z f) = true) ⊆
        S_pair.biUnion branch := by
      intro f hf
      obtain ⟨hfR, hfm⟩ := (Finset.mem_filter.mp hf).2
      have hcf : c.eval (hjpSliceInput z f) = true :=
        (OrAndOrCircuit.evalMiddle_eq_true_iff C m _).mp hfm idx hidx_m
      obtain ⟨⟨v, pol⟩, hv_mem, hv_lit⟩ := (Cslib.Logic.PL.Clause.eval_eq_true_iff _ _).mp hcf
      have hy₀_lit_false : y₀ v ≠ pol := by
        intro heq
        have hct := (Cslib.Logic.PL.Clause.eval_eq_true_iff y₀ c).mpr ⟨(v, pol), hv_mem, heq⟩
        rw [hc_false] at hct
        cases hct
      rcases v with ⟨b, i, j⟩
      have hpol_true : pol = true := by
        cases pol
        · have hy1 : y₀ (b, i, j) = true := by
            cases hbv : y₀ (b, i, j)
            · exact absurd hbv hy₀_lit_false
            · rfl
          have hf0 : hjpSliceInput z f (b, i, j) = false := by
            simpa [Cslib.Logic.PL.Literal.eval] using hv_lit
          have hle_b : y₀ (b, i, j) ≤ hjpSliceInput z f (b, i, j) := by
            by_cases hiR : i ∈ R
            · by_cases hj : j = φ i
              · simp [y₀, hjpSliceInput, hiR, hj, hfR i hiR]
              · simp [y₀, hjpSliceInput, hiR, hj, hfR i hiR]
            · simp only [y₀, hjpSliceInput, hiR, ↓reduceIte]
              split_ifs
              · exact Bool.le_true _
              · exact le_rfl
          rw [hy1, hf0] at hle_b
          exact False.elim (absurd hle_b (by decide))
        · rfl
      subst hpol_true
      have hy0_f : y₀ (b, i, j) = false :=
        Bool.eq_false_of_not_eq_true hy₀_lit_false
      have hf_t : hjpSliceInput z f (b, i, j) = true := by
        simpa [Cslib.Logic.PL.Literal.eval] using hv_lit
      have hi_notR : i ∉ R := by
        intro hiR
        have hsame : hjpSliceInput z f (b, i, j) = y₀ (b, i, j) := by
          simp [hjpSliceInput, y₀, hiR, hfR i hiR]
        rw [hsame, hy0_f] at hf_t
        cases hf_t
      have hj_eq : j = f i := by
        by_contra hjne
        have hsame : hjpSliceInput z f (b, i, j) = y₀ (b, i, j) := by
          simp [hjpSliceInput, y₀, hi_notR, hjne]
        rw [hsame, hy0_f] at hf_t
        cases hf_t
      have hp_S : (i, j) ∈ S_pair := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(b, i, j), ?_, rfl⟩, hi_notR⟩
        exact mem_clausePosVars_iff.mpr hv_mem
      refine Finset.mem_biUnion.mpr ⟨(i, j), hp_S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        hfm⟩⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrR
      · simp [hj_eq]
      · have hrne : r ≠ i := fun heq => hi_notR (heq ▸ hrR)
        simp [Function.update_of_ne hrne, hfR r hrR]
    have hS_card : S_pair.card ≤ ℓ - 1 := by
      calc S_pair.card ≤ ((clausePosVars c).image Prod.snd).card := Finset.card_filter_le _ _
        _ ≤ (clausePosVars c).card := Finset.card_image_le
        _ ≤ ℓ - 1 := hc_small
    have hbranch_le : ∀ p ∈ S_pair, (branch p).card ≤ (ℓ - 1) ^ k' := by
      intro ⟨i, j⟩ hpS
      have hi_notR : i ∉ R := (Finset.mem_filter.mp hpS).2
      have hcard_ins : n - (insert i R).card = k' := by
        rw [Finset.card_insert_of_notMem hi_notR]
        omega
      exact ih (insert i R) (Function.update φ i j) hcard_ins
    calc (Finset.univ.filter _).card
        ≤ (S_pair.biUnion branch).card := Finset.card_le_card hcover_F
      _ ≤ ∑ p ∈ S_pair, (branch p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S_pair, (ℓ - 1) ^ k' := Finset.sum_le_sum hbranch_le
      _ = S_pair.card * (ℓ - 1) ^ k' := by simp
      _ ≤ (ℓ - 1) * (ℓ - 1) ^ k' := Nat.mul_le_mul_right _ hS_card
      _ = (ℓ - 1) ^ (k' + 1) := by rw [pow_succ']

/-- **Proposition 27 (sharp form for $\ell \ge 2$).** For `2 ≤ ℓ`, every
$\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ circuit computing `iteratedInt n d` satisfies
$\min(2^\ell, (d / (\ell - 1))^n) \le \max(\text{bottomCount}, \text{topFanIn}) \le \text{size}$. -/
theorem orAndOr_iteratedInt_hjp_lowerBound_sharp {n d ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (C : OrAndOrCircuit (TwoOVVar n d))
    (heval : ∀ x, C.eval x = iteratedInt n d x) :
    min ((2 : ℝ) ^ ℓ) (((d : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ n) ≤
        (max C.bottomCount C.topFanIn : ℝ) ∧
    min ((2 : ℝ) ^ ℓ) (((d : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ n) ≤ (C.size : ℝ) := by
  classical
  have hmax_le_size : (max C.bottomCount C.topFanIn : ℝ) ≤ (C.size : ℝ) := by
    exact_mod_cast C.max_bottomCount_topFanIn_le_size
  suffices h : min ((2 : ℝ) ^ ℓ) (((d : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ n) ≤
      (max C.bottomCount C.topFanIn : ℝ) by
    exact ⟨h, h.trans hmax_le_size⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htop : 1 ≤ C.topFanIn := by
      refine OrAndOrCircuit.topFanIn_pos_of_eval_eq_true (x := fun _ => true) ?_
      rw [heval, iteratedInt_eq_true_iff]
      intro i
      exact i.elim0
    have h1 : ((d : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ 0 = 1 := pow_zero _
    rw [h1]
    have h1m : (1 : ℝ) ≤ (max C.bottomCount C.topFanIn : ℝ) := by
      exact_mod_cast le_trans htop (le_max_right _ _)
    exact (min_le_right _ _).trans h1m
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : (((0 : ℕ) : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ n = 0 := by simp [hn.ne']
    rw [h0]
    exact (min_le_right _ _).trans (le_max_of_le_left (Nat.cast_nonneg _))
  have htop_pos : 1 ≤ C.topFanIn := by
    refine OrAndOrCircuit.topFanIn_pos_of_eval_eq_true (x := fun _ => true) ?_
    rw [heval, iteratedInt_eq_true_iff]
    intro _
    exact ⟨⟨0, hd⟩, rfl, rfl⟩
  by_cases hdℓ : d < ℓ
  · have hdl1 : d ≤ ℓ - 1 := by omega
    have hlt1 : (d : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < ℓ - 1))]
      exact_mod_cast hdl1
    have hpow : ((d : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ n ≤ 1 :=
      pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlt1
    have h1m : (1 : ℝ) ≤ (max C.bottomCount C.topFanIn : ℝ) := by
      exact_mod_cast le_trans htop_pos (le_max_right _ _)
    exact (min_le_right _ _).trans (hpow.trans h1m)
  have hℓd : ℓ ≤ d := le_of_not_gt hdℓ
  by_cases hbot : 2 ^ ℓ ≤ C.bottomCount
  · have hreal : (2 : ℝ) ^ ℓ ≤ (max C.bottomCount C.topFanIn : ℝ) := by
      exact_mod_cast hbot.trans (le_max_left _ _)
    exact (min_le_left _ _).trans hreal
  have hbot_lt : C.bottomCount < 2 ^ ℓ := lt_of_not_ge hbot
  have hℓnd : ℓ ≤ n * d := hℓd.trans (Nat.le_mul_of_pos_left d hn)
  obtain ⟨z, hz⟩ := exists_goodZ_of_bottomCount_lt hℓnd C hbot_lt
  let acc (m : List (Fin C.bottom.length)) : Finset (Fin n → Fin d) :=
    Finset.univ.filter fun f : Fin n → Fin d =>
      (∀ i ∈ (∅ : Finset (Fin n)), f i = (fun _ => ⟨0, hd⟩) i) ∧
      C.evalMiddle m (hjpSliceInput z f) = true
  have hcover : (Finset.univ : Finset (Fin n → Fin d)) ⊆ C.middle.toFinset.biUnion acc := by
    intro f _
    have hc : C.eval (hjpSliceInput z f) = true :=
      (heval (hjpSliceInput z f)).trans (iteratedInt_hjpSliceInput z f)
    obtain ⟨m, hm, hmf⟩ := (OrAndOrCircuit.eval_eq_true_iff C _).mp hc
    refine Finset.mem_biUnion.mpr ⟨m, List.mem_toFinset.mpr hm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi => False.elim (by simp at hi), hmf⟩⟩
  have hnat : d ^ n ≤ C.topFanIn * (ℓ - 1) ^ n := by
    calc d ^ n = (Finset.univ : Finset (Fin n → Fin d)).card := by simp
      _ ≤ (C.middle.toFinset.biUnion acc).card := Finset.card_le_card hcover
      _ ≤ ∑ m ∈ C.middle.toFinset, (acc m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ C.middle.toFinset, (ℓ - 1) ^ n := by
          refine Finset.sum_le_sum fun m hm => ?_
          exact card_middle_slice_le_aux C heval z hz m (List.mem_toFinset.mp hm) n
            ∅ (fun _ => ⟨0, hd⟩) (by simp)
      _ = C.middle.toFinset.card * (ℓ - 1) ^ n := by simp
      _ ≤ C.topFanIn * (ℓ - 1) ^ n :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le C.middle)
  have hreal_nat : (d : ℝ) ^ n ≤ (C.topFanIn : ℝ) * ((ℓ - 1 : ℕ) : ℝ) ^ n := by
    exact_mod_cast hnat
  have hℓposR : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ℓ - 1)
  have hdiv : ((d : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ n ≤ (C.topFanIn : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hℓposR n)]
    exact hreal_nat
  have htopR : (C.topFanIn : ℝ) ≤ (max C.bottomCount C.topFanIn : ℝ) := by
    exact_mod_cast le_max_right C.bottomCount C.topFanIn
  exact (min_le_right _ _).trans (hdiv.trans htopR)

/-- **Proposition 27 (unconditional Håstad–Jukna–Pudlák bound for $S_{n,d}$).** For any
`n d ℓ : ℕ`, every $\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ circuit computing
`iteratedInt n d` satisfies
$$\min\left(2^\ell,\; (d / \ell)^n\right) \le \max(\text{bottomCount},
  \text{topFanIn}) \le \text{size}.$$ -/
theorem orAndOr_iteratedInt_hjp_lowerBound (n d ℓ : ℕ)
    (C : OrAndOrCircuit (TwoOVVar n d))
    (heval : ∀ x, C.eval x = iteratedInt n d x) :
    min ((2 : ℝ) ^ ℓ) (((d : ℝ) / (ℓ : ℝ)) ^ n) ≤
        (max C.bottomCount C.topFanIn : ℝ) ∧
    min ((2 : ℝ) ^ ℓ) (((d : ℝ) / (ℓ : ℝ)) ^ n) ≤ (C.size : ℝ) := by
  classical
  have hmax_le_size : (max C.bottomCount C.topFanIn : ℝ) ≤ (C.size : ℝ) := by
    exact_mod_cast C.max_bottomCount_topFanIn_le_size
  suffices h : min ((2 : ℝ) ^ ℓ) (((d : ℝ) / (ℓ : ℝ)) ^ n) ≤
      (max C.bottomCount C.topFanIn : ℝ) by
    exact ⟨h, h.trans hmax_le_size⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htop : 1 ≤ C.topFanIn := by
      refine OrAndOrCircuit.topFanIn_pos_of_eval_eq_true (x := fun _ => true) ?_
      rw [heval, iteratedInt_eq_true_iff]
      intro i
      exact i.elim0
    have h1 : ((d : ℝ) / (ℓ : ℝ)) ^ 0 = 1 := pow_zero _
    rw [h1]
    have h1m : (1 : ℝ) ≤ (max C.bottomCount C.topFanIn : ℝ) := by
      exact_mod_cast le_trans htop (le_max_right _ _)
    exact (min_le_right _ _).trans h1m
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : (((0 : ℕ) : ℝ) / (ℓ : ℝ)) ^ n = 0 := by simp [hn.ne']
    rw [h0]
    exact (min_le_right _ _).trans (le_max_of_le_left (Nat.cast_nonneg _))
  have htop_pos : 1 ≤ C.topFanIn := by
    refine OrAndOrCircuit.topFanIn_pos_of_eval_eq_true (x := fun _ => true) ?_
    rw [heval, iteratedInt_eq_true_iff]
    intro _
    exact ⟨⟨0, hd⟩, rfl, rfl⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · have h1m : (1 : ℝ) ≤ (max C.bottomCount C.topFanIn : ℝ) := by
      exact_mod_cast le_trans htop_pos (le_max_right _ _)
    calc min ((2 : ℝ) ^ 0) (((d : ℝ) / ((0 : ℕ) : ℝ)) ^ n)
        ≤ (2 : ℝ) ^ 0 := min_le_left _ _
      _ = 1 := by norm_num
      _ ≤ (max C.bottomCount C.topFanIn : ℝ) := h1m
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    by_cases hbot : 2 ≤ C.bottomCount
    · have hreal : (2 : ℝ) ^ 1 ≤ (max C.bottomCount C.topFanIn : ℝ) := by
        exact_mod_cast hbot.trans (le_max_left _ _)
      exact (min_le_left _ _).trans hreal
    · exfalso
      have hbot_lt : C.bottomCount < 2 ^ 1 := by omega
      have h1nd : 1 ≤ n * d := Nat.mul_pos hn hd
      obtain ⟨z, hz⟩ := exists_goodZ_of_bottomCount_lt h1nd C hbot_lt
      let acc (m : List (Fin C.bottom.length)) : Finset (Fin n → Fin d) :=
        Finset.univ.filter fun f : Fin n → Fin d =>
          (∀ i ∈ (∅ : Finset (Fin n)), f i = (fun _ => ⟨0, hd⟩) i) ∧
          C.evalMiddle m (hjpSliceInput z f) = true
      have hcover : (Finset.univ : Finset (Fin n → Fin d)) ⊆ C.middle.toFinset.biUnion acc := by
        intro f _
        have hc : C.eval (hjpSliceInput z f) = true :=
          (heval (hjpSliceInput z f)).trans (iteratedInt_hjpSliceInput z f)
        obtain ⟨m, hm, hmf⟩ := (OrAndOrCircuit.eval_eq_true_iff C _).mp hc
        refine Finset.mem_biUnion.mpr ⟨m, List.mem_toFinset.mpr hm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi => False.elim (by simp at hi), hmf⟩⟩
      have hnat : d ^ n ≤ C.topFanIn * (1 - 1) ^ n := by
        calc d ^ n = (Finset.univ : Finset (Fin n → Fin d)).card := by simp
          _ ≤ (C.middle.toFinset.biUnion acc).card := Finset.card_le_card hcover
          _ ≤ ∑ m ∈ C.middle.toFinset, (acc m).card := Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ C.middle.toFinset, (1 - 1) ^ n := by
              refine Finset.sum_le_sum fun m hm => ?_
              exact card_middle_slice_le_aux C heval z hz m (List.mem_toFinset.mp hm) n
                ∅ (fun _ => ⟨0, hd⟩) (by simp)
          _ = C.middle.toFinset.card * (1 - 1) ^ n := by simp
          _ ≤ C.topFanIn * (1 - 1) ^ n :=
              Nat.mul_le_mul_right _ (List.toFinset_card_le C.middle)
      have h0 : (1 - 1) ^ n = 0 := by simp [hn.ne']
      rw [h0, mul_zero] at hnat
      have hpos : 0 < d ^ n := Nat.pow_pos hd
      omega
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hsharp := (orAndOr_iteratedInt_hjp_lowerBound_sharp hℓ2 C heval).1
    have hmono : ((d : ℝ) / (ℓ : ℝ)) ^ n ≤ ((d : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ n := by
      refine pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ n
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) ?_ ?_
      · exact_mod_cast (by omega : 0 < ℓ - 1)
      · exact_mod_cast Nat.sub_le ℓ 1
    exact (min_le_min_left _ hmono).trans hsharp

/-- **Proposition 27 (`AltFormula` version).** Any depth-3 OR-top alternating formula
computing `iteratedInt n d ∘ e` along `e : Fin (2 * n * d) ≃ TwoOVVar n d` has `AltFormula.size`
at least `min (2 ^ ℓ) ((d / ℓ) ^ n)`. -/
theorem altFormula_iteratedInt_hjp_lowerBound {n d : ℕ} (ℓ : ℕ)
    (f : Cslib.Circuits.Boolean.AltFormula (2 * n * d) 3)
    (e : Fin (2 * n * d) ≃ TwoOVVar n d)
    (heval : ∀ x : Fin (2 * n * d) → Bool,
      Cslib.Circuits.Boolean.AltFormula.eval .or f x = iteratedInt n d (x ∘ e.symm)) :
    min ((2 : ℝ) ^ ℓ) (((d : ℝ) / (ℓ : ℝ)) ^ n) ≤
      (Cslib.Circuits.Boolean.AltFormula.size f : ℝ) := by
  let C0 := OrAndOrCircuit.ofCNFList f
  let ρ : Fin (2 * n * d) → Bool ⊕ TwoOVVar n d := fun v => .inr (e v)
  let C := C0.restrictProj ρ
  have hevalC : ∀ y : TwoOVVar n d → Bool, C.eval y = iteratedInt n d y := by
    intro y
    rw [OrAndOrCircuit.restrictProj_eval]
    have h0 : C0.eval (OrAndOrCircuit.evalProj ρ y) =
        Cslib.Circuits.Boolean.AltFormula.eval .or f (OrAndOrCircuit.evalProj ρ y) :=
      OrAndOrCircuit.ofCNFList_eval_altFormula f _
    rw [h0, heval]
    congr 1
    funext v
    have hp : ρ (e.symm v) = .inr v := by simp [ρ]
    exact OrAndOrCircuit.evalProj_eq_inr hp y
  have hbound := (orAndOr_iteratedInt_hjp_lowerBound n d ℓ C hevalC).2
  have hsz : C.size ≤ Cslib.Circuits.Boolean.AltFormula.size f :=
    (OrAndOrCircuit.restrictProj_size_le ρ C0).trans
      (OrAndOrCircuit.ofCNFList_size_eq_altFormula_size f).le
  exact hbound.trans (by exact_mod_cast hsz)

end Prop27

/-! ### Reduction from $S_{n,
  \lfloor d / n \rfloor}$ to $2\text{-}\mathrm{Int}_{n,d}$ (Theorem 28) -/

section Theorem28

/-- Explicit coordinate projection reducing $S_{n, q}$ ($q = d / n$) to
$2\text{-}\mathrm{Int}_{n,d}$: in block `i : Fin n` of length `q`, tuple $A'$ sets
`a'_{i, i*q + j} = a_{i, j}` and `1` elsewhere within `n * q`, while tuple $B'$ sets
`b'_{i, i*q + j} = b_{i, j}` and `0` elsewhere; coordinates `≥ n * q` are `0`. -/
@[expose] def twoIntToIteratedIntProj (n d : ℕ) : TwoOVVar n d → Bool ⊕ TwoOVVar n (d / n) :=
  fun (b, i, l) =>
    if hlt : l.val < n * (d / n) then
      if l.val / (d / n) = i.val then
        .inr (b, i, ⟨l.val % (d / n), Nat.mod_lt _ (by
          by_contra hq0
          have hq : d / n = 0 := Nat.eq_zero_of_not_pos hq0
          rw [hq, mul_zero] at hlt
          exact Nat.not_lt_zero _ hlt)⟩)
      else
        .inl (!b)
    else
      .inl false

/-- Correctness of `twoIntToIteratedIntProj`: evaluating $2\text{-}\mathrm{Int}_{n,d}$ on
`evalProj (twoIntToIteratedIntProj n d) x` equals `iteratedInt n (d / n) x` whenever `n ≤ d`. -/
theorem twoInt_evalProj_eq_iteratedInt {n d : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    (x : TwoOVVar n (d / n) → Bool) :
    twoInt n d (OrAndOrCircuit.evalProj (twoIntToIteratedIntProj n d) x) =
      iteratedInt n (d / n) x := by
  have hqpos : 0 < d / n := Nat.div_pos hnd hn
  have hnq_le : n * (d / n) ≤ d := Nat.mul_div_le d n
  rw [Bool.eq_iff_iff, twoInt_eq_true_iff, iteratedInt_eq_true_iff]
  constructor
  · intro h i
    obtain ⟨l, hl0, hl1⟩ := h i i
    by_cases hlt : l.val < n * (d / n)
    · by_cases hblk : l.val / (d / n) = i.val
      · have hp0 : twoIntToIteratedIntProj n d (false, i, l) =
            .inr (false, i, ⟨l.val % (d / n), Nat.mod_lt _ hqpos⟩) := by
          simp [twoIntToIteratedIntProj, hlt, hblk]
        have hp1 : twoIntToIteratedIntProj n d (true, i, l) =
            .inr (true, i, ⟨l.val % (d / n), Nat.mod_lt _ hqpos⟩) := by
          simp [twoIntToIteratedIntProj, hlt, hblk]
        exact ⟨⟨l.val % (d / n), Nat.mod_lt _ hqpos⟩,
          (OrAndOrCircuit.evalProj_eq_inr hp0 x).symm.trans hl0,
          (OrAndOrCircuit.evalProj_eq_inr hp1 x).symm.trans hl1⟩
      · have hp1 : twoIntToIteratedIntProj n d (true, i, l) = .inl false := by
          simp [twoIntToIteratedIntProj, hlt, hblk]
        have hf := (OrAndOrCircuit.evalProj_eq_inl hp1 x).symm.trans hl1
        cases hf
    · have hp0 : twoIntToIteratedIntProj n d (false, i, l) = .inl false := by
        simp [twoIntToIteratedIntProj, hlt]
      have hf := (OrAndOrCircuit.evalProj_eq_inl hp0 x).symm.trans hl0
      cases hf
  · intro h i j
    by_cases hij : i = j
    · subst hij
      obtain ⟨r, hr0, hr1⟩ := h i
      let lval := i.val * (d / n) + r.val
      have hlval_lt_nq : lval < n * (d / n) := by
        have hi1 : i.val + 1 ≤ n := i.isLt
        calc i.val * (d / n) + r.val
            < i.val * (d / n) + d / n := Nat.add_lt_add_left r.isLt _
          _ = (i.val + 1) * (d / n) := by ring
          _ ≤ n * (d / n) := Nat.mul_le_mul_right _ hi1
      have hdiv : lval / (d / n) = i.val := by
        dsimp [lval]
        rw [add_comm, Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : lval % (d / n) = r.val := by
        dsimp [lval]
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      let l : Fin d := ⟨lval, lt_of_lt_of_le hlval_lt_nq hnq_le⟩
      have hp0 : twoIntToIteratedIntProj n d (false, i, l) = .inr (false, i, r) := by
        simp [twoIntToIteratedIntProj, l, hlval_lt_nq, hdiv, hmod]
      have hp1 : twoIntToIteratedIntProj n d (true, i, l) = .inr (true, i, r) := by
        simp [twoIntToIteratedIntProj, l, hlval_lt_nq, hdiv, hmod]
      exact ⟨l, (OrAndOrCircuit.evalProj_eq_inr hp0 x).trans hr0,
        (OrAndOrCircuit.evalProj_eq_inr hp1 x).trans hr1⟩
    · obtain ⟨r, _, hr1⟩ := h j
      let lval := j.val * (d / n) + r.val
      have hlval_lt_nq : lval < n * (d / n) := by
        have hj1 : j.val + 1 ≤ n := j.isLt
        calc j.val * (d / n) + r.val
            < j.val * (d / n) + d / n := Nat.add_lt_add_left r.isLt _
          _ = (j.val + 1) * (d / n) := by ring
          _ ≤ n * (d / n) := Nat.mul_le_mul_right _ hj1
      have hdiv : lval / (d / n) = j.val := by
        dsimp [lval]
        rw [add_comm, Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : lval % (d / n) = r.val := by
        dsimp [lval]
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      have hne_ij : j.val ≠ i.val := Fin.val_ne_of_ne (Ne.symm hij)
      let l : Fin d := ⟨lval, lt_of_lt_of_le hlval_lt_nq hnq_le⟩
      have hp0 : twoIntToIteratedIntProj n d (false, i, l) = .inl true := by
        simp [twoIntToIteratedIntProj, l, hlval_lt_nq, hdiv, hne_ij]
      have hp1 : twoIntToIteratedIntProj n d (true, j, l) = .inr (true, j, r) := by
        simp [twoIntToIteratedIntProj, l, hlval_lt_nq, hdiv, hmod]
      exact ⟨l, OrAndOrCircuit.evalProj_eq_inl hp0 x,
        (OrAndOrCircuit.evalProj_eq_inr hp1 x).trans hr1⟩

/-- **Theorem 28 ($\Sigma_3$ exponential lower bound for $2\text{-}\mathrm{Int}_{n,d}$).**
For all `n ≥ 1`, `d ≥ 1`, and `ℓ : ℕ`, every
$\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ circuit computing $2\text{-}\mathrm{Int}_{n,d}$
has size at least $\min\{2^\ell, (d / (n \ell))^n\}$. -/
theorem orAndOr_twoInt_exp_lowerBound {n d : ℕ} (hn : 1 ≤ n) (_hd : 1 ≤ d) (ℓ : ℕ)
    (C : OrAndOrCircuit (TwoOVVar n d))
    (heval : ∀ x, C.eval x = twoInt n d x) :
    min ((2 : ℝ) ^ ℓ) (((d : ℝ) / ((n : ℝ) * (ℓ : ℝ))) ^ n) ≤ (C.size : ℝ) := by
  have h1C : (1 : ℝ) ≤ (C.size : ℝ) := by
    exact_mod_cast C.one_le_size
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · exact (min_le_left _ _).trans (by simpa using h1C)
  by_cases hle1 : (d : ℝ) ≤ (n : ℝ) * (ℓ : ℝ)
  · have hdiv : (d : ℝ) / ((n : ℝ) * (ℓ : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hle1
    have hpow : ((d : ℝ) / ((n : ℝ) * (ℓ : ℝ))) ^ n ≤ 1 :=
      pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) (by positivity)) hdiv
    exact (min_le_right _ _).trans (hpow.trans h1C)
  have hgt1 : (n : ℝ) * (ℓ : ℝ) < (d : ℝ) := lt_of_not_ge hle1
  have hnat_gt : n * ℓ < d := by exact_mod_cast hgt1
  have hnd : n ≤ d := (Nat.le_mul_of_pos_right n hℓpos).trans hnat_gt.le
  let C' := C.restrictProj (twoIntToIteratedIntProj n d)
  have heval' : ∀ x, C'.eval x = iteratedInt n (d / n) x := by
    intro x
    rw [OrAndOrCircuit.restrictProj_eval, heval, twoInt_evalProj_eq_iteratedInt hn hnd]
  have hsz_le : (C'.size : ℝ) ≤ (C.size : ℝ) :=
    by exact_mod_cast C.restrictProj_size_le (twoIntToIteratedIntProj n d)
  rcases Nat.eq_or_lt_of_le hℓpos with hℓ1 | hℓ2
  · subst hℓ1
    have hqge1 : 1 ≤ d / n := Nat.div_pos hnd hn
    have h2 : (2 : ℝ) ^ 1 ≤ (max C'.bottomCount C'.topFanIn : ℝ) := by
      by_cases hbot : 2 ≤ C'.bottomCount
      · exact_mod_cast hbot.trans (le_max_left _ _)
      · exfalso
        have hbot_lt : C'.bottomCount < 2 := lt_of_not_ge hbot
        have h1nd : 1 ≤ n * (d / n) := Nat.mul_pos hn hqge1
        obtain ⟨z, hz⟩ := exists_goodZ_of_bottomCount_lt h1nd C' (by simpa using hbot_lt)
        have hd_pos : 0 < d / n := hqge1
        let acc (m : List (Fin C'.bottom.length)) : Finset (Fin n → Fin (d / n)) :=
          Finset.univ.filter fun f : Fin n → Fin (d / n) =>
            (∀ i ∈ (∅ : Finset (Fin n)), f i = (fun _ => ⟨0, hd_pos⟩) i) ∧
            C'.evalMiddle m (hjpSliceInput z f) = true
        have hcover : (Finset.univ : Finset (Fin n → Fin (d / n))) ⊆
            C'.middle.toFinset.biUnion acc := by
          intro f _
          have hc : C'.eval (hjpSliceInput z f) = true :=
            (heval' (hjpSliceInput z f)).trans (iteratedInt_hjpSliceInput z f)
          obtain ⟨m, hm, hmf⟩ := (OrAndOrCircuit.eval_eq_true_iff C' _).mp hc
          refine Finset.mem_biUnion.mpr ⟨m, List.mem_toFinset.mpr hm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi => False.elim (by simp at hi), hmf⟩⟩
        have hnat : (d / n) ^ n ≤ C'.topFanIn * (1 - 1) ^ n := by
          calc (d / n) ^ n = (Finset.univ : Finset (Fin n → Fin (d / n))).card := by simp
            _ ≤ (C'.middle.toFinset.biUnion acc).card := Finset.card_le_card hcover
            _ ≤ ∑ m ∈ C'.middle.toFinset, (acc m).card := Finset.card_biUnion_le
            _ ≤ ∑ _m ∈ C'.middle.toFinset, (1 - 1) ^ n := by
                refine Finset.sum_le_sum fun m hm => ?_
                exact card_middle_slice_le_aux C' heval' z hz m (List.mem_toFinset.mp hm) n
                  ∅ (fun _ => ⟨0, hd_pos⟩) (by simp)
            _ = C'.middle.toFinset.card * (1 - 1) ^ n := by simp
            _ ≤ C'.topFanIn * (1 - 1) ^ n :=
                Nat.mul_le_mul_right _ (List.toFinset_card_le C'.middle)
        have h0 : (1 - 1) ^ n = 0 := by simp [show n ≠ 0 by omega]
        rw [h0, mul_zero] at hnat
        have hpos : 0 < (d / n) ^ n := Nat.pow_pos hd_pos
        omega
    have hmax_le : (max C'.bottomCount C'.topFanIn : ℝ) ≤ (C'.size : ℝ) := by
      exact_mod_cast C'.max_bottomCount_topFanIn_le_size
    exact (min_le_left _ _).trans (h2.trans (hmax_le.trans hsz_le))
  · have hqgeℓ : ℓ ≤ d / n := by
      rw [Nat.le_div_iff_mul_le hn, mul_comm]
      exact hnat_gt.le
    have hd_lt : d < n * (d / n + 1) := by
      have := Nat.lt_div_mul_add hn (a := d)
      nlinarith
    have hnat_cmp : d * (ℓ - 1) ≤ (d / n) * (n * ℓ) := by
      have h1 : (d / n + 1) * (ℓ - 1) ≤ (d / n) * ℓ := by
        calc (d / n + 1) * (ℓ - 1) = (d / n) * (ℓ - 1) + (ℓ - 1) := by ring
          _ ≤ (d / n) * (ℓ - 1) + d / n := Nat.add_le_add_left (by omega) _
          _ = (d / n) * (ℓ - 1 + 1) := by ring
          _ = (d / n) * ℓ := by rw [Nat.sub_add_cancel hℓpos]
      calc d * (ℓ - 1) ≤ n * (d / n + 1) * (ℓ - 1) :=
            Nat.mul_le_mul_right _ hd_lt.le
        _ = n * ((d / n + 1) * (ℓ - 1)) := by ring
        _ ≤ n * ((d / n) * ℓ) := Nat.mul_le_mul_left _ h1
        _ = (d / n) * (n * ℓ) := by ring
    have hreal_cmp : (d : ℝ) / ((n : ℝ) * (ℓ : ℝ)) ≤
        (((d / n : ℕ) : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
      have hℓ1pos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ℓ - 1)
      have hnℓpos : (0 : ℝ) < (n : ℝ) * (ℓ : ℝ) := by positivity
      rw [div_le_div_iff₀ hnℓpos hℓ1pos]
      exact_mod_cast hnat_cmp
    have hpow_cmp : ((d : ℝ) / ((n : ℝ) * (ℓ : ℝ))) ^ n ≤
        (((d / n : ℕ) : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ n :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by positivity)) hreal_cmp n
    have hsharp := (orAndOr_iteratedInt_hjp_lowerBound_sharp hℓ2 C' heval').2
    exact (min_le_min_left _ hpow_cmp).trans (hsharp.trans hsz_le)

end Theorem28

/-! ### Theorem 3: Exponential $\Pi_3$ ($\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$)
Lower Bounds for $2\text{-}\mathrm{OV}_{n,d}$ and $k\text{-}\mathrm{OV}_{n,d}$ -/

section Theorem3

/-- De Morgan dual of an `AndOrAndCircuit`: negating every bottom literal produces an
`OrAndOrCircuit` of identical size whose output is the negation of `C.eval`. -/
@[expose] def andOrAndNegate {V : Type*} (C : AndOrAndCircuit V) : OrAndOrCircuit V where
  bottom := C.bottom.map fun t => t.map fun l => (l.1, !l.2)
  middle := C.middle.map fun m => m.map fun i => ⟨i.val, by simp⟩

@[simp] theorem andOrAndNegate_size {V : Type*} (C : AndOrAndCircuit V) :
    (andOrAndNegate C).size = C.size := by
  simp [andOrAndNegate, OrAndOrCircuit.size_eq, AndOrAndCircuit.size_eq]

@[simp] theorem andOrAndNegate_topFanIn {V : Type*} (C : AndOrAndCircuit V) :
    (andOrAndNegate C).topFanIn = C.topFanIn := by
  simp [andOrAndNegate, OrAndOrCircuit.topFanIn_eq, AndOrAndCircuit.topFanIn_eq]

theorem andOrAndNegate_middle {V : Type*} (C : AndOrAndCircuit V) :
    (andOrAndNegate C).middle =
      C.middle.map fun m => m.map fun i => ⟨i.val, by simp [andOrAndNegate]⟩ :=
  rfl

theorem andOrAndNegate_bottom {V : Type*} (C : AndOrAndCircuit V) :
    (andOrAndNegate C).bottom = C.bottom.map fun t => t.map fun l => (l.1, !l.2) :=
  rfl

private theorem clause_eval_negateTerm {V : Type*} (x : V → Bool) (t : Cslib.Logic.PL.Term V) :
    Cslib.Logic.PL.Clause.eval x (t.map fun l => (l.1, !l.2)) = !Cslib.Logic.PL.Term.eval x t := by
  induction t with
  | nil => rfl
  | cons l t ih =>
    simp only [List.map_cons, Cslib.Logic.PL.Clause.eval_cons,
      Cslib.Logic.PL.Term.eval_cons, ih, Bool.not_and]
    congr 1
    simp only [Cslib.Logic.PL.Literal.eval]
    cases x l.1 <;> cases l.2 <;> rfl

@[simp] theorem eval_andOrAndNegate {V : Type*} (C : AndOrAndCircuit V) (x : V → Bool) :
    (andOrAndNegate C).eval x = !C.eval x := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', OrAndOrCircuit.eval_eq_true_iff, Bool.eq_false_iff,
    ne_eq, AndOrAndCircuit.eval_eq_true_iff]
  simp only [andOrAndNegate, OrAndOrCircuit.evalMiddle_eq_true_iff,
    AndOrAndCircuit.evalMiddle_eq_true_iff, List.get_eq_getElem, List.getElem_map,
    clause_eval_negateTerm]
  constructor
  · rintro ⟨m', hm', hm'true⟩ hall
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨i, hi, hit⟩ := hall m hm
    have h1 := hm'true ⟨i.val, by simp⟩ (List.mem_map.mpr ⟨i, hi, rfl⟩)
    simp [hit] at h1
  · intro hnot
    push Not at hnot
    obtain ⟨m, hm, hmf⟩ := hnot
    refine ⟨m.map fun i => ⟨i.val, by simp⟩, List.mem_map.mpr ⟨m, hm, rfl⟩, fun j hj => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have hfi : (C.bottom[i.val]).eval x = false :=
      Bool.eq_false_of_not_eq_true fun ht => hmf i hi ht
    simp [hfi]

/-- **Theorem 3 (general form for $2\text{-}\mathrm{OV}_{n,d}$).** For `n ≥ 1`, `d ≥ 1`, and
any `ℓ : ℕ`, every $\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$ circuit computing
`twoOV n d` has size at least $\min\{2^\ell, (d / (n \ell))^n\}$. -/
theorem andOrAnd_twoOV_exp_lowerBound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (ℓ : ℕ)
    (C : AndOrAndCircuit (TwoOVVar n d))
    (heval : ∀ x, C.eval x = twoOV n d x) :
    min ((2 : ℝ) ^ ℓ) (((d : ℝ) / ((n : ℝ) * (ℓ : ℝ))) ^ n) ≤ (C.size : ℝ) := by
  have heval_neg : ∀ x, (andOrAndNegate C).eval x = twoInt n d x := by
    intro x
    rw [eval_andOrAndNegate, heval x, twoOV_eq_not_twoInt, Bool.not_not]
  rw [← andOrAndNegate_size C]
  exact orAndOr_twoInt_exp_lowerBound hn hd ℓ (andOrAndNegate C) heval_neg

/-- **Theorem 3 ($2\text{-}\mathrm{OV}_{n,d}$ when $d \ge 2 n^2$).** Every
$\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$ circuit computing $2\text{-}\mathrm{OV}_{n,d}$
when $d \ge 2 n^2$ has total size at least $2^n$. -/
theorem andOrAnd_twoOV_two_pow_n_lowerBound {n d : ℕ} (hd : 2 * n ^ 2 ≤ d)
    (C : AndOrAndCircuit (TwoOVVar n d))
    (heval : ∀ x, C.eval x = twoOV n d x) :
    2 ^ n ≤ C.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using C.one_le_size
  have hd1 : 1 ≤ d := by nlinarith
  have hreal := andOrAnd_twoOV_exp_lowerBound hn hd1 n C heval
  have hmin : (2 : ℝ) ^ n ≤ min ((2 : ℝ) ^ n) (((d : ℝ) / ((n : ℝ) * (n : ℝ))) ^ n) := by
    refine le_min le_rfl ?_
    refine pow_le_pow_left₀ (by norm_num) ?_ n
    have hn2 : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by positivity
    rw [le_div_iff₀ hn2]
    have hnat : 2 * (n * n) ≤ d := by nlinarith
    exact_mod_cast hnat
  have hcast : ((2 ^ n : ℕ) : ℝ) ≤ (C.size : ℝ) := by
    exact_mod_cast hmin.trans hreal
  exact Nat.cast_le.mp hcast

/-- Projection embedding `twoOV n d` into `kOV k n d` when `2 ≤ k`: tuples `0` and `1` read the
two inputs of `twoOV`, while tuples `2, ..., k - 1` are all-`true` (`1`). -/
@[expose] def kOVToTwoOVProj (k n d : ℕ) : KOVVar k n d → Bool ⊕ TwoOVVar n d :=
  fun (i, j, l) =>
    if i.val = 0 then .inr (false, j, l)
    else if i.val = 1 then .inr (true, j, l)
    else .inl true

/-- Correctness of `kOVToTwoOVProj`: when `2 ≤ k`, `1 ≤ n`, `1 ≤ d`, evaluating `kInt k n d` on
the projection equals `twoInt n d`. -/
theorem kInt_evalProj_eq_twoInt {k n d : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (x : TwoOVVar n d → Bool) :
    kInt k n d (OrAndOrCircuit.evalProj (kOVToTwoOVProj k n d) x) = twoInt n d x := by
  rw [Bool.eq_iff_iff, kInt_eq_true_iff, twoInt_eq_true_iff]
  constructor
  · intro h i j
    let a : Fin k → Fin n := fun r =>
      if r.val = 0 then i else if r.val = 1 then j else ⟨0, hn⟩
    obtain ⟨l, hl⟩ := h a
    have h0 : kOVToTwoOVProj k n d (⟨0, by omega⟩, a ⟨0, by omega⟩, l) =
        .inr (false, i, l) := by
      simp [kOVToTwoOVProj, a]
    have h1 : kOVToTwoOVProj k n d (⟨1, by omega⟩, a ⟨1, by omega⟩, l) =
        .inr (true, j, l) := by
      simp [kOVToTwoOVProj, a]
    exact ⟨l, (OrAndOrCircuit.evalProj_eq_inr h0 x).symm.trans (hl ⟨0, by omega⟩),
      (OrAndOrCircuit.evalProj_eq_inr h1 x).symm.trans (hl ⟨1, by omega⟩)⟩
  · intro h a
    obtain ⟨l, hl0, hl1⟩ := h (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)
    refine ⟨l, fun r => ?_⟩
    by_cases hr0 : r.val = 0
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
      have hp : kOVToTwoOVProj k n d (r, a r, l) = .inr (false, a ⟨0, by omega⟩, l) := by
        simp [kOVToTwoOVProj, hreq]
      exact (OrAndOrCircuit.evalProj_eq_inr hp x).trans hl0
    · by_cases hr1 : r.val = 1
      · have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1
        have hp : kOVToTwoOVProj k n d (r, a r, l) = .inr (true, a ⟨1, by omega⟩, l) := by
          simp [kOVToTwoOVProj, hreq]
        exact (OrAndOrCircuit.evalProj_eq_inr hp x).trans hl1
      · have hp : kOVToTwoOVProj k n d (r, a r, l) = .inl true := by
          simp [kOVToTwoOVProj, hr0, hr1]
        exact OrAndOrCircuit.evalProj_eq_inl hp x

/-- **Theorem 3 (for general $k \ge 2$ and $d \ge 2 n^2$).** Every
$\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$ circuit computing $k\text{-}\mathrm{OV}_{n,d}$
when $k \ge 2$ and $d \ge 2 n^2$ has total size at least $2^n$. -/
theorem andOrAnd_kOV_two_pow_n_lowerBound {k n d : ℕ} (hk : 2 ≤ k) (hd : 2 * n ^ 2 ≤ d)
    (C : AndOrAndCircuit (KOVVar k n d))
    (heval : ∀ x, C.eval x = kOV k n d x) :
    2 ^ n ≤ C.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using C.one_le_size
  have hd1 : 1 ≤ d := by nlinarith
  let C_neg : OrAndOrCircuit (KOVVar k n d) := andOrAndNegate C
  let C' : OrAndOrCircuit (TwoOVVar n d) := C_neg.restrictProj (kOVToTwoOVProj k n d)
  have heval' : ∀ x, C'.eval x = twoInt n d x := by
    intro x
    rw [OrAndOrCircuit.restrictProj_eval, eval_andOrAndNegate, heval, kOV_eq_not_kInt,
      Bool.not_not, kInt_evalProj_eq_twoInt hk hn x]
  have hreal := orAndOr_twoInt_exp_lowerBound hn hd1 n C' heval'
  have hmin : (2 : ℝ) ^ n ≤ min ((2 : ℝ) ^ n) (((d : ℝ) / ((n : ℝ) * (n : ℝ))) ^ n) := by
    refine le_min le_rfl ?_
    refine pow_le_pow_left₀ (by norm_num) ?_ n
    have hn2 : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by positivity
    rw [le_div_iff₀ hn2]
    have hnat : 2 * (n * n) ≤ d := by nlinarith
    exact_mod_cast hnat
  have hsz : C'.size ≤ C.size :=
    (OrAndOrCircuit.restrictProj_size_le _ C_neg).trans (andOrAndNegate_size C).le
  have hle : ((2 ^ n : ℕ) : ℝ) ≤ (C.size : ℝ) :=
    (by exact_mod_cast le_rfl : ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n).trans
      (hmin.trans (hreal.trans (by exact_mod_cast hsz)))
  exact Nat.cast_le.mp hle

end Theorem3

end Papers.lipics_stacs_2024_25
