module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Gil, "Improved Deterministic
   Distributed Maximum Weight Independent Set Approximation in Sparse Graphs", arXiv:2402.09011,
   https://arxiv.org/abs/2402.09011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.OrientedCycle.Linial

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Ω(log* n)` Oriented-Cycle Lower Bound for MWIS Approximation (Section 5, `[CzygrinowHW08]`)

This module formalizes the `[CzygrinowHW08]` / `[LenzenW08]` `Ω(log* n)` round lower bound cited at
the end of Section 5 (`main.tex:660-666`) unconditionally under standard Lean axioms, building on
`Cslib.Distributed.OrientedCycle.Algorithm` and `Cslib.Distributed.OrientedCycle.LocalRule`:

1. **Erdős–Rado Hypergraph Ramsey Theorem (`ramsey_hypergraph`)**: proves from first principles
   that for any `m ≥ 1`, `s, r : ℕ`, finite set `R : Finset ℕ` with `ramseyBound m s r ≤ R.card`,
   and `2`-coloring `f : (Fin m → ℕ) → Bool` of strictly increasing `m`-tuples, there is either a
   `false`-monochromatic `s`-subset or a `true`-monochromatic `r`-subset of `R`.
2. **Finite & `log*` Lower Bound (`czygrinow_hw_finite_bound`, `czygrinow_hw_logStar_le`)**: any
   `t`-round (`t ≥ 1`) deterministic `LOCAL` algorithm finding an independent set of size at least
   `n / k` (`k ≥ 1`, `n ≥ 2`) on every oriented `n`-cycle with distinct identifiers below `n`
   satisfies `Nat.logStar n ≤ 8 * t + 8 + Nat.logStar (4 * k * t + 4 * t + 4)`.
3. **Asymptotic Impossibility (`czygrinow_hw_lower_bound`)**: no family of deterministic
   `o(log* n)`-round `LOCAL` algorithms finds an independent set of size at least
   `n / (c * log* n)` on all sufficiently large oriented `n`-cycles.

## Main definitions

* `ramseyBound`: explicit Erdős–Rado hypergraph Ramsey tower bound.
* `FindsCycleIndepSet`: `t`-round `LOCAL` independent set of size `≥ n / k` on oriented `n`-cycles.

## Main results

* `ramsey_hypergraph`: Erdős–Rado hypergraph Ramsey theorem.
* `czygrinow_hw_finite_bound`, `czygrinow_hw_logStar_le`, `czygrinow_hw_lower_bound`:
  `Ω(log* n)` oriented-cycle lower bound (`[CzygrinowHW08]`, `[LenzenW08]`, `main.tex:662-665`).
-/

public section

namespace Papers.arxiv_2402_09011

open Cslib.Distributed.OrientedCycle Finset

section OrientedCycleLowerBound

/-- Explicit Erdős–Rado hypergraph Ramsey tower bound for `m`-uniform `2`-colorings (`m ≥ 1`). -/
@[expose] def ramseyBound : ℕ → ℕ → ℕ → ℕ
  | 0, s, r => s + r
  | 1, s, r => s + r
  | m + 2, s, r => 2 ^ (2 ^ (ramseyBound (m + 1) s r + 3))

private theorem logStar_two_pow_le (x : ℕ) : Nat.logStar (2 ^ x) ≤ Nat.logStar x + 1 := by
  rw [Nat.logStar_le_iff]
  change 2 ^ x ≤ 2 ^ Nat.twoTower (Nat.logStar x)
  exact Nat.pow_le_pow_right (by decide) (Nat.le_twoTower_logStar x)

private theorem logStar_add_three_le (x : ℕ) : Nat.logStar (x + 3) ≤ Nat.logStar x + 2 := by
  cases x with
  | zero =>
    rw [Nat.logStar_le_iff]
    decide
  | succ x' =>
    have hle : x' + 1 + 3 ≤ 2 ^ (2 ^ (x' + 1)) := by
      have h1 : x' + 1 < 2 ^ (x' + 1) := Nat.lt_two_pow_self
      have h2pow : 2 ≤ 2 ^ (x' + 1) := by
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos x')
        simpa using h
      have h3 : 2 ^ (x' + 1) + 2 ≤ 2 ^ (2 ^ (x' + 1)) := by
        have h4 : ∀ y, 2 ≤ y → y + 2 ≤ 2 ^ y := by
          intro y hy
          induction y with
          | zero => omega
          | succ y ihy =>
            by_cases h2y : y = 1
            · subst h2y; decide
            · have := ihy (by omega); rw [pow_succ]; omega
        exact h4 (2 ^ (x' + 1)) h2pow
      omega
    exact (Nat.logStar_mono hle).trans ((logStar_two_pow_le _).trans (Nat.add_le_add_right
      (logStar_two_pow_le (x' + 1)) 1))

theorem logStar_ramseyBound_le (m s r : ℕ) :
    Nat.logStar (ramseyBound m s r) ≤ 4 * m + Nat.logStar (s + r) := by
  induction m with
  | zero => simp [ramseyBound]
  | succ m ih =>
    cases m with
    | zero => simp [ramseyBound]
    | succ m' =>
      change Nat.logStar (2 ^ (2 ^ (ramseyBound (m' + 1) s r + 3))) ≤ _
      have h1 := logStar_two_pow_le (2 ^ (ramseyBound (m' + 1) s r + 3))
      have h2 := logStar_two_pow_le (ramseyBound (m' + 1) s r + 3)
      have h3 := logStar_add_three_le (ramseyBound (m' + 1) s r)
      omega

/-- **Erdős–Rado Hypergraph Ramsey Theorem**: for every `m ≥ 1`, `s, r : ℕ`, finite set
`R : Finset ℕ` with `ramseyBound m s r ≤ R.card`, and coloring `f : (Fin m → ℕ) → Bool`, there
exists either a subset `S ⊆ R` of size `s` on which `f` is constantly `false` on all strictly
increasing `m`-tuples, or a subset `T ⊆ R` of size `r` on which `f` is constantly `true`. -/
theorem ramsey_hypergraph : ∀ (m : ℕ) (_hm : 1 ≤ m) (s r : ℕ) (R : Finset ℕ)
    (f : (Fin m → ℕ) → Bool),
    ramseyBound m s r ≤ R.card →
    (∃ S ⊆ R, S.card = s ∧ ∀ a : Fin m → ℕ, StrictMono a → (∀ i, a i ∈ S) → f a = false) ∨
    (∃ T ⊆ R, T.card = r ∧ ∀ a : Fin m → ℕ, StrictMono a → (∀ i, a i ∈ T) → f a = true) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ s r R f hR
      let Rf := R.filter fun x => f (fun _ => x) = false
      let Rt := R.filter fun x => f (fun _ => x) = true
      have hsum : Rf.card + Rt.card = R.card := by
        have h := Finset.card_filter_add_card_filter_not (s := R)
          (p := fun x => f (fun _ => x) = false)
        have hrt : (R.filter fun x => ¬ f (fun _ => x) = false) = Rt := by
          ext x; simp [Rt]
        rw [hrt] at h; exact h
      change s + r ≤ R.card at hR
      by_cases hsf : s ≤ Rf.card
      · left
        obtain ⟨S, hSRf, hScard⟩ := Finset.exists_subset_card_eq hsf
        refine ⟨S, hSRf.trans (Finset.filter_subset _ _), hScard, fun a _ ha => ?_⟩
        have ha0 := (Finset.mem_filter.1 (hSRf (ha 0))).2
        have heq : a = fun _ => a 0 := by funext i; fin_cases i; rfl
        rw [heq]; exact ha0
      · right
        have hrt : r ≤ Rt.card := by omega
        obtain ⟨T, hTRt, hTcard⟩ := Finset.exists_subset_card_eq hrt
        refine ⟨T, hTRt.trans (Finset.filter_subset _ _), hTcard, fun a _ ha => ?_⟩
        have ha0 := (Finset.mem_filter.1 (hTRt (ha 0))).2
        have heq : a = fun _ => a 0 := by funext i; fin_cases i; rfl
        rw [heq]; exact ha0
    | succ m' =>
      intro _ s r R f hR
      classical
      let m := m' + 1
      let L := ramseyBound m s r + 1
      let E : ℕ → ℕ := fun i => ∑ j ∈ Finset.Ico i L, (2 ^ (j + 1) + 1)
      have hE_zero : E 0 ≤ 2 ^ (ramseyBound m s r + 3) := by
        have hsum_pow : ∀ k, (∑ j ∈ Finset.range k, (2 ^ (j + 1) + 1)) ≤ 2 ^ (k + 2) := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ]
            have hpow1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
            have h2a : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
            have h2b : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) * 2 := pow_succ 2 (k + 2)
            omega
        have h0 := hsum_pow L
        simpa [E, Nat.Ico_zero_eq_range, L] using h0
      have hE_step : ∀ i < L, E i = (2 ^ (i + 1) + 1) + E (i + 1) := fun i hi => by
        dsimp only [E]
        have hico : Finset.Ico i L = insert i (Finset.Ico (i + 1) L) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp)]
      -- Inductive Erdős–Rado greedy chain construction.
      have hchain : ∀ i ≤ L,
          ∃ (x : Fin i → ℕ) (A : Finset ℕ),
            StrictMono x ∧ (∀ j, x j ∈ R) ∧ A ⊆ R ∧
            (∀ a ∈ A, ∀ j, x j < a) ∧ 2 ^ E i ≤ A.card ∧
            (∀ (t : Fin m → Fin i), StrictMono t →
              ∀ y₁ ∈ A, ∀ y₂ ∈ A, f (Fin.snoc (x ∘ t) y₁) = f (Fin.snoc (x ∘ t) y₂)) ∧
            (∀ (j : Fin i) (t : Fin m → Fin i), StrictMono t → (∀ u, t u < j) →
              ∀ y ∈ A, f (Fin.snoc (x ∘ t) (x j)) = f (Fin.snoc (x ∘ t) y)) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨Fin.elim0, R, fun a => Fin.elim0 a, fun j => Fin.elim0 j, Subset.rfl,
            fun _ _ j => Fin.elim0 j, (Nat.pow_le_pow_right (by decide) hE_zero).trans hR,
            fun t => Fin.elim0 (t ⟨0, by omega⟩), fun j => Fin.elim0 j⟩
        | succ i ihi =>
          intro hi
          obtain ⟨x, A, hx_mono, hxR, hAR, hAgt, hAcard, hAhom, hApast⟩ := ihi (by omega)
          have hAne : A.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le Nat.one_le_two_pow hAcard)
          let xi : ℕ := A.min' hAne
          have hxiA : xi ∈ A := Finset.min'_mem A hAne
          have hxi_lt : ∀ a ∈ A.erase xi, xi < a := fun a ha =>
            lt_of_le_of_ne (Finset.min'_le A a (Finset.mem_of_mem_erase ha))
              (Finset.ne_of_mem_erase ha).symm
          let x' : Fin (i + 1) → ℕ := Fin.snoc x xi
          have hx'_mono : StrictMono x' := by
            intro a b hab
            revert hab
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · intro hab
              exact absurd hab (not_lt_of_ge (Fin.le_last b))
            · refine Fin.lastCases ?_ (fun b' => ?_) b
              · intro _
                simp only [x', Fin.snoc_castSucc, Fin.snoc_last]
                exact hAgt xi hxiA a'
              · intro hab
                simp only [x', Fin.snoc_castSucc]
                exact hx_mono (Fin.castSucc_lt_castSucc_iff.1 hab)
          -- Signature of each `y ∈ A.erase xi` over all `m`-subsets of `Fin (i + 1)`.
          let sig : ℕ → (Finset (Fin (i + 1)) → Bool) := fun y S =>
            if hS : S.card = m then
              f (Fin.snoc (x' ∘ S.orderEmbOfFin hS) y)
            else false
          have hcard_cod : Fintype.card (Finset (Fin (i + 1)) → Bool) = 2 ^ (2 ^ (i + 1)) := by
            simp [Fintype.card_finset]
          have hAe_card : 2 ^ (2 ^ (i + 1)) * 2 ^ E (i + 1) ≤ (A.erase xi).card := by
            rw [Finset.card_erase_of_mem hxiA]
            have hstep := hE_step i (by omega)
            rw [hstep, pow_add, pow_succ] at hAcard
            have h1 : 1 ≤ 2 ^ (2 ^ (i + 1)) * 2 ^ E (i + 1) :=
              Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
            have h2 : 2 ^ (2 ^ (i + 1)) * 2 * 2 ^ E (i + 1) =
                2 ^ (2 ^ (i + 1)) * 2 ^ E (i + 1) + 2 ^ (2 ^ (i + 1)) * 2 ^ E (i + 1) := by ring
            omega
          have hmaps : Set.MapsTo sig (A.erase xi : Set ℕ)
              (Finset.univ : Finset (Finset (Fin (i + 1)) → Bool)) := fun _ _ => Finset.mem_univ _
          have hmul_le : (Finset.univ : Finset (Finset (Fin (i + 1)) → Bool)).card *
              2 ^ E (i + 1) ≤ (A.erase xi).card := by
            rw [Finset.card_univ, hcard_cod]
            exact hAe_card
          have hne_cod : (Finset.univ : Finset (Finset (Fin (i + 1)) → Bool)).Nonempty :=
            ⟨fun _ => false, Finset.mem_univ _⟩
          obtain ⟨g0, _, hg0_card⟩ :=
            Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps hne_cod hmul_le
          let A' := (A.erase xi).filter fun y => sig y = g0
          have hA'subA : A' ⊆ A :=
            (Finset.filter_subset _ _).trans (Finset.erase_subset xi A)
          refine ⟨x', A', hx'_mono, ?_, hA'subA.trans hAR, ?_, hg0_card, ?_, ?_⟩
          · intro j
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [x', Fin.snoc_last]; exact hAR hxiA
            · simp only [x', Fin.snoc_castSucc]; exact hxR j'
          · intro a ha j
            have ha_erase : a ∈ A.erase xi := (Finset.mem_filter.1 ha).1
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [x', Fin.snoc_last]; exact hxi_lt a ha_erase
            · simp only [x', Fin.snoc_castSucc]; exact hAgt a (hA'subA ha) j'
          · intro t ht y₁ hy₁ y₂ hy₂
            let S : Finset (Fin (i + 1)) := Finset.univ.image t
            have hScard : S.card = m := by
              rw [Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin]
            have hemb_eq : (S.orderEmbOfFin hScard : Fin m → Fin (i + 1)) = t := by
              have hrange : Set.range (S.orderEmbOfFin hScard) = Set.range t := by
                simp [S, Finset.range_orderEmbOfFin]
              have hmono1 : StrictMono (S.orderEmbOfFin hScard) :=
                (S.orderEmbOfFin hScard).strictMono
              exact (StrictMono.range_inj_of_wellFoundedLT hmono1 ht).1 hrange
            have hsig1 : sig y₁ S = f (Fin.snoc (x' ∘ t) y₁) := by
              simp only [sig, hScard, ↓reduceDIte, hemb_eq]
            have hsig2 : sig y₂ S = f (Fin.snoc (x' ∘ t) y₂) := by
              simp only [sig, hScard, ↓reduceDIte, hemb_eq]
            have heq_g : sig y₁ = sig y₂ :=
              (Finset.mem_filter.1 hy₁).2.trans (Finset.mem_filter.1 hy₂).2.symm
            rw [← hsig1, ← hsig2, heq_g]
          · intro j t ht hlt y hy
            revert hlt
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · intro hlt
              simp only [x', Fin.snoc_last]
              have ht_lt : ∀ u, (t u).1 < i := fun u => Fin.lt_def.1 (hlt u)
              let t₀ : Fin m → Fin i := fun u => ⟨(t u).1, ht_lt u⟩
              have ht₀_mono : StrictMono t₀ := fun a b hab => ht hab
              have hcomp : x' ∘ t = x ∘ t₀ := by
                funext u
                have htu : t u = (t₀ u).castSucc := Fin.ext rfl
                simp only [Function.comp_def, htu, x', Fin.snoc_castSucc]
              rw [hcomp]
              exact hAhom t₀ ht₀_mono xi hxiA y (hA'subA hy)
            · intro hlt
              simp only [x', Fin.snoc_castSucc]
              have ht_lt : ∀ u, (t u).1 < j'.1 := fun u => hlt u
              let t₀ : Fin m → Fin i := fun u => ⟨(t u).1, lt_trans (ht_lt u) j'.2⟩
              have ht₀_mono : StrictMono t₀ := fun a b hab => ht hab
              have hcomp : x' ∘ t = x ∘ t₀ := by
                funext u
                have htu : t u = (t₀ u).castSucc := Fin.ext rfl
                simp only [Function.comp_def, htu, x', Fin.snoc_castSucc]
              rw [hcomp]
              exact hApast j' t₀ ht₀_mono (fun u => ht_lt u) y (hA'subA hy)
      obtain ⟨x, A, hx_mono, hxR, _, hAgt, hAcard, _, hApast⟩ := hchain L le_rfl
      have hAne : A.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le Nat.one_le_two_pow hAcard)
      obtain ⟨yStar, hyStar⟩ := hAne
      -- Define induced `m`-coloring `g` on the `ramseyBound m s r`-element set `R' = image x`.
      let R' : Finset ℕ := (Finset.univ : Finset (Fin (ramseyBound m s r))).image
        fun j => x j.castSucc
      have hR'_sub : R' ⊆ R := by
        intro a ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ha
        exact hxR j.castSucc
      have hR'_card : R'.card = ramseyBound m s r := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have := hx_mono.injective h; exact Fin.castSucc_injective _ this),
          Finset.card_univ, Fintype.card_fin]
      let g : (Fin m → ℕ) → Bool := fun a => f (Fin.snoc a yStar)
      have hrel : ∀ (a : Fin (m + 1) → ℕ), StrictMono a → (∀ u, a u ∈ R') →
          f a = g (Fin.init a) := by
        intro a ha_mono ha_mem
        have hex : ∀ u : Fin (m + 1), ∃ j : Fin L, x j = a u := fun u => by
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 (ha_mem u)
          exact ⟨j'.castSucc, hj'⟩
        choose idx hidx using hex
        have hidx_mono : StrictMono idx := fun u v huv => by
          by_contra hge
          have hle : idx v ≤ idx u := le_of_not_gt hge
          have : x (idx v) ≤ x (idx u) := hx_mono.monotone hle
          rw [hidx u, hidx v] at this
          exact absurd (ha_mono huv) (not_lt_of_ge this)
        let t : Fin m → Fin L := fun u => idx u.castSucc
        have ht_mono : StrictMono t := fun u v huv => hidx_mono (by simpa using huv)
        have ht_lt : ∀ u : Fin m, t u < idx (Fin.last m) := fun u =>
          hidx_mono (Fin.castSucc_lt_last u)
        have ha_eq : a = Fin.snoc (x ∘ t) (x (idx (Fin.last m))) := by
          funext u
          refine Fin.lastCases ?_ (fun u' => ?_) u
          · simp [hidx]
          · simp [t, hidx]
        have hinit_eq : Fin.init a = x ∘ t := by
          funext u; simp [Fin.init, t, hidx]
        rw [hinit_eq, ha_eq, hApast (idx (Fin.last m)) t ht_mono ht_lt yStar hyStar]
      rcases ih (by omega : 1 ≤ m) s r R' g (le_of_eq hR'_card.symm) with
        ⟨S, hSR', hScard, hSfalse⟩ | ⟨T, hTR', hTcard, hTtrue⟩
      · left
        refine ⟨S, hSR'.trans hR'_sub, hScard, fun a ha_mono haS => ?_⟩
        rw [hrel a ha_mono fun u => hSR' (haS u)]
        exact hSfalse (Fin.init a) (fun u v huv => ha_mono (by simpa using huv))
          fun u => haS u.castSucc
      · right
        refine ⟨T, hTR'.trans hR'_sub, hTcard, fun a ha_mono haT => ?_⟩
        rw [hrel a ha_mono fun u => hTR' (haT u)]
        exact hTtrue (Fin.init a) (fun u v huv => ha_mono (by simpa using huv))
          fun u => haT u.castSucc

/-- An `Algorithm ℕ S Bool` finds an independent set of size at least `n / k` on every oriented
`n`-cycle with distinct identifiers below `n` in `t` rounds. -/
@[expose] def FindsCycleIndepSet {S : Type*} (A : Algorithm ℕ S Bool) (n t k : ℕ) : Prop :=
  ∀ x : ZMod n → ℕ, Function.Injective x → (∀ v, x v < n) →
    (∀ v : ZMod n, ¬ (A.run x t v = true ∧ A.run x t (v + 1) = true)) ∧
    n ≤ k * (Finset.univ.filter fun i : Fin n => A.run x t (i : ZMod n) = true).card

private def localWindowColoring {O : Type*} {t : ℕ} (F : LocalRule ℕ O t)
    (b : Fin (2 * t + 1) → ℕ) : O :=
  F.toFun fun j => b (Fin.clamp (j + t).toNat (2 * t))

/-- Helper: greedily peel disjoint `false`-monochromatic `s`-subsets from `R` until fewer than
`ramseyBound m s (m + 1)` elements remain. -/
private theorem peel_false_blocks {m s : ℕ} (hm : 1 ≤ m) (hs_pos : 0 < s)
    (f : (Fin m → ℕ) → Bool)
    (R : Finset ℕ)
    (hind : ∀ b : Fin (m + 1) → ℕ, StrictMono b → (∀ i, b i ∈ R) →
      ¬ (f (Fin.init b) = true ∧ f (Fin.tail b) = true)) :
    ∃ (blocks : List (Finset ℕ)) (rem : Finset ℕ),
      (∀ B ∈ blocks, B.card = s ∧
        ∀ a : Fin m → ℕ, StrictMono a → (∀ i, a i ∈ B) → f a = false) ∧
      blocks.Pairwise Disjoint ∧
      (∀ B ∈ blocks, Disjoint B rem) ∧
      (blocks.foldr (· ∪ ·) rem = R) ∧
      rem.card < ramseyBound m s (m + 1) := by
  classical
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind c ih =>
    by_cases hlt : R.card < ramseyBound m s (m + 1)
    · exact ⟨[], R, by simp, List.Pairwise.nil, by simp, rfl, hlt⟩
    · have hge : ramseyBound m s (m + 1) ≤ R.card := le_of_not_gt hlt
      rcases ramsey_hypergraph m hm s (m + 1) R f hge with
        ⟨S, hSR, hScard, hSfalse⟩ | ⟨T, hTR, hTcard, hTtrue⟩
      · have hlt_card : (R \ S).card < c := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hSR, ← hcard]
          have : S.card ≤ R.card := Finset.card_le_card hSR
          omega
        obtain ⟨blocks, rem, hbl, hpw, hdisj, hfold, hrem⟩ :=
          ih (R \ S).card hlt_card (R \ S)
            (fun b hb hmem => hind b hb fun i => (Finset.mem_sdiff.1 (hmem i)).1) rfl
        have hS_disj_all : ∀ B ∈ blocks, Disjoint S B := by
          intro B hB
          have hBsub : B ⊆ R \ S := by
            rw [← hfold]
            have hsub_fold : ∀ (l : List (Finset ℕ)), B ∈ l → B ⊆ l.foldr (· ∪ ·) rem := by
              intro l hl
              induction l with
              | nil => cases hl
              | cons X xs ihxs =>
                rcases List.mem_cons.1 hl with rfl | hmem
                · exact Finset.subset_union_left
                · exact (ihxs hmem).trans Finset.subset_union_right
            exact hsub_fold blocks hB
          exact Disjoint.mono_right hBsub disjoint_sdiff_self_right
        have hS_disj_rem : Disjoint S rem := by
          have hremsub : rem ⊆ R \ S := by
            rw [← hfold]
            have hsub_fold : ∀ (l : List (Finset ℕ)), rem ⊆ l.foldr (· ∪ ·) rem := by
              intro l
              induction l with
              | nil => exact Subset.rfl
              | cons X xs ihxs => exact ihxs.trans Finset.subset_union_right
            exact hsub_fold blocks
          exact Disjoint.mono_right hremsub disjoint_sdiff_self_right
        refine ⟨S :: blocks, rem, ?_, List.pairwise_cons.2 ⟨hS_disj_all, hpw⟩, ?_, ?_, hrem⟩
        · intro B hB
          rcases List.mem_cons.1 hB with rfl | hmem
          · exact ⟨hScard, hSfalse⟩
          · exact hbl B hmem
        · intro B hB
          rcases List.mem_cons.1 hB with rfl | hmem
          · exact hS_disj_rem
          · exact hdisj B hmem
        · simp only [List.foldr_cons, hfold]
          exact Finset.union_sdiff_of_subset hSR
      · exfalso
        let b : Fin (m + 1) → ℕ := T.orderEmbOfFin hTcard
        have hb_mono : StrictMono b := (T.orderEmbOfFin hTcard).strictMono
        have hb_mem : ∀ i, b i ∈ T := fun i => Finset.orderEmbOfFin_mem T hTcard i
        have h1 : f (Fin.init b) = true :=
          hTtrue (Fin.init b) (fun u v huv => hb_mono (by simpa using huv)) fun u => hb_mem _
        have h2 : f (Fin.tail b) = true :=
          hTtrue (Fin.tail b) (fun u v huv => hb_mono (by simpa using huv)) fun u => hb_mem _
        exact hind b hb_mono (fun i => hTR (hb_mem i)) ⟨h1, h2⟩

/-- **Finite `CzygrinowHW08` / `LenzenW08` Lower Bound (`main.tex:662-665`)**:
if a `t`-round deterministic `LOCAL` algorithm `A` (`t ≥ 1`) finds an independent set of size at
least `n / k` (`k ≥ 1`, `n ≥ 2`) on every oriented `n`-cycle with distinct identifiers below `n`,
then `n < 2 * k * ramseyBound (2 * t + 1) (4 * k * t + 2 * t + 2) (2 * t + 2)`. -/
theorem czygrinow_hw_finite_bound {S : Type*} {A : Algorithm ℕ S Bool} {n t k : ℕ}
    (ht : 1 ≤ t) (hk : 1 ≤ k) (hn : 2 ≤ n) (hA : FindsCycleIndepSet A n t k) :
    n < 2 * k * ramseyBound (2 * t + 1) (4 * k * t + 2 * t + 2) (2 * t + 2) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let F := A.toLocalRule t
  let f : (Fin (2 * t + 1) → ℕ) → Bool := localWindowColoring F
  let s := 4 * k * t + 2 * t + 2
  by_contra hge
  have hnge : 2 * k * ramseyBound (2 * t + 1) s (2 * t + 2) ≤ n := le_of_not_gt hge
  have h2t2_le_n : 2 * t + 2 ≤ n := by
    have hrb : 2 * t + 2 ≤ ramseyBound (2 * t + 1) s (2 * t + 2) := by
      have hmono : ∀ m a b, a + b ≤ ramseyBound m a b := by
        intro m a b
        induction m with
        | zero => simp [ramseyBound]
        | succ m ih =>
          cases m with
          | zero => simp [ramseyBound]
          | succ m' =>
            change a + b ≤ 2 ^ (2 ^ (ramseyBound (m' + 1) a b + 3))
            have h1 : ramseyBound (m' + 1) a b + 3 < 2 ^ (ramseyBound (m' + 1) a b + 3) :=
              Nat.lt_two_pow_self
            have h2 : 2 ^ (ramseyBound (m' + 1) a b + 3) <
                2 ^ (2 ^ (ramseyBound (m' + 1) a b + 3)) := Nat.lt_two_pow_self
            omega
      have := hmono (2 * t + 1) s (2 * t + 2)
      omega
    nlinarith
  -- Step 1: `f = localWindowColoring F` has the shift-independence property on `Finset.range n`.
  have hind : ∀ b : Fin (2 * t + 2) → ℕ, StrictMono b → (∀ i, b i ∈ Finset.range n) →
      ¬ (f (Fin.init b) = true ∧ f (Fin.tail b) = true) := by
    intro b hb hbn ⟨hf1, hf2⟩
    have hbn' : ∀ i, b i < n := fun i => Finset.mem_range.1 (hbn i)
    have key : ∀ {m : ℕ} (g : Fin m → ℕ), Function.Injective g → (∀ i, g i < n) →
        Function.Injective fun i => ((g i : ℕ) : ZMod n) := fun g hgi hgn i j h => hgi <| by
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (hgn i), Nat.mod_eq_of_lt (hgn j)] using
        congrArg ZMod.val h
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _
      (key (m := 2 * t + 2) Fin.val Fin.val_injective fun i => by omega)
      (key b hb.injective hbn')
    let x : ZMod n → ℕ := fun v => (σ v).val
    have hx_inj : Function.Injective x := fun _ _ h => σ.injective (ZMod.val_injective n h)
    have hx_lt : ∀ v, x v < n := fun v => ZMod.val_lt _
    have hxb : ∀ i : Fin (2 * t + 2), x (i : ℕ) = b i := fun i => by
      simp only [x, hσ, ZMod.val_natCast, Nat.mod_eq_of_lt (hbn' i)]
    have hwin : ∀ j : ℤ, -(t : ℤ) ≤ j → j ≤ t →
        window x (t : ZMod n) j = Fin.init b (Fin.clamp (j + t).toNat (2 * t)) ∧
        window x ((t : ZMod n) + 1) j = Fin.tail b (Fin.clamp (j + t).toNat (2 * t)) := by
      intro j hj₁ hj₂
      obtain ⟨m, hm⟩ : ∃ m : ℕ, j + t = m := ⟨(j + t).toNat, by omega⟩
      have hm2 : m ≤ 2 * t := by omega
      have hcl : (Fin.clamp (j + t).toNat (2 * t) : ℕ) = m := by
        simp only [Fin.coe_clamp, hm, Int.toNat_natCast]; omega
      have hmz : (j : ZMod n) + (t : ZMod n) = (m : ZMod n) := by
        simpa using congrArg (Int.cast : ℤ → ZMod n) hm
      constructor
      · have hv : (t : ZMod n) + (j : ZMod n) = ((m : ℕ) : ZMod n) := by rw [add_comm]; exact hmz
        simp only [window, hv, Fin.init]
        rw [show ((m : ℕ) : ZMod n) = (((⟨m, by omega⟩ : Fin (2 * t + 2)) : ℕ) : ZMod n) from rfl,
          hxb]
        congr 1; ext; exact hcl.symm
      · have hv : (t : ZMod n) + 1 + (j : ZMod n) = ((m + 1 : ℕ) : ZMod n) := by
          calc
            (t : ZMod n) + 1 + (j : ZMod n) = ((j : ZMod n) + (t : ZMod n)) + 1 := by ring
            _ = (m : ZMod n) + 1 := by rw [hmz]
            _ = ((m + 1 : ℕ) : ZMod n) := by push_cast; rfl
        simp only [window, hv, Fin.tail]
        rw [show ((m + 1 : ℕ) : ZMod n) =
          (((⟨m + 1, by omega⟩ : Fin (2 * t + 2)) : ℕ) : ZMod n) from rfl, hxb]
        congr 1; ext; change m + 1 = (Fin.clamp (j + t).toNat (2 * t) : ℕ) + 1; omega
    have h1 : A.run x t (t : ZMod n) = f (Fin.init b) := by
      rw [A.run_eq_apply x t]
      exact F.toFun_congr fun j hj₁ hj₂ => (hwin j hj₁ hj₂).1
    have h2 : A.run x t ((t : ZMod n) + 1) = f (Fin.tail b) := by
      rw [A.run_eq_apply x t]
      exact F.toFun_congr fun j hj₁ hj₂ => (hwin j hj₁ hj₂).2
    exact (hA x hx_inj hx_lt).1 (t : ZMod n) ⟨h1.trans hf1, h2.trans hf2⟩
  -- Step 2: Peel disjoint `false`-cliques `blocks` of size `s` from `Finset.range n`.
  obtain ⟨blocks, rem, hbl, hpw, hdisj, hfold, hrem_lt⟩ :=
    peel_false_blocks (m := 2 * t + 1) (s := s) (by omega) (by omega) f (Finset.range n) hind
  -- Step 3: Concatenate sorted blocks followed by `rem` into a list of length `n`.
  let sortBlock : Finset ℕ → List ℕ := fun B => B.sort (· ≤ ·)
  let bigList : List ℕ := (blocks.map sortBlock).flatten ++ sortBlock rem
  have hmem_sort : ∀ (B : Finset ℕ) (a : ℕ), a ∈ sortBlock B ↔ a ∈ B := fun B _ =>
    Finset.mem_sort (· ≤ ·)
  have hlen_sort : ∀ B : Finset ℕ, (sortBlock B).length = B.card := fun _ =>
    Finset.length_sort (· ≤ ·)
  have hnodup_sort : ∀ B : Finset ℕ, (sortBlock B).Nodup := fun B =>
    Finset.sort_nodup B (· ≤ ·)
  have hmem_big : ∀ a : ℕ, a ∈ bigList ↔ a < n := by
    intro a
    rw [← Finset.mem_range, ← hfold]
    have haux : ∀ (l : List (Finset ℕ)),
        a ∈ (l.map sortBlock).flatten ++ sortBlock rem ↔ a ∈ l.foldr (· ∪ ·) rem := by
      intro l
      induction l with
      | nil => simp [hmem_sort]
      | cons B Bs ihBs =>
        simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.mem_append,
          List.foldr_cons, Finset.mem_union, hmem_sort, ihBs]
    exact haux blocks
  have hnodup_big : bigList.Nodup := by
    have haux : ∀ (l : List (Finset ℕ)), l.Pairwise Disjoint → (∀ B ∈ l, Disjoint B rem) →
        ((l.map sortBlock).flatten ++ sortBlock rem).Nodup := by
      intro l hpl hdl
      induction l with
      | nil => simpa using hnodup_sort rem
      | cons B Bs ihBs =>
        obtain ⟨hBdisj, hBspw⟩ := List.pairwise_cons.1 hpl
        simp only [List.map_cons, List.flatten_cons, List.append_assoc]
        refine List.nodup_append.2 ⟨hnodup_sort B,
          ihBs hBspw fun X hX => hdl X (List.mem_cons_of_mem B hX), ?_⟩
        intro a haB b hbRest hEq
        subst hEq
        have haB' : a ∈ B := (hmem_sort B a).1 haB
        rcases List.mem_append.1 hbRest with haFlat | haRem
        · obtain ⟨l', hl', hal'⟩ := List.mem_flatten.1 haFlat
          obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hl'
          exact Finset.disjoint_left.1 (hBdisj X hX) haB' ((hmem_sort X a).1 hal')
        · exact Finset.disjoint_left.1 (hdl B (List.mem_cons_self ..)) haB'
            ((hmem_sort rem a).1 haRem)
    exact haux blocks hpw hdisj
  have hlen_big : bigList.length = n := by
    have htoFinset : bigList.toFinset = Finset.range n := by
      ext a; simp [hmem_big]
    rw [← List.toFinset_card_of_nodup hnodup_big, htoFinset, Finset.card_range]
  have hlen_blocks : (blocks.map sortBlock).flatten.length = blocks.length * s := by
    have haux : ∀ (l : List (Finset ℕ)), (∀ B ∈ l, B.card = s) →
        (l.map sortBlock).flatten.length = l.length * s := by
      intro l hl
      induction l with
      | nil => simp
      | cons B Bs ihBs =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          hlen_sort, hl B (List.mem_cons_self ..),
          ihBs fun X hX => hl X (List.mem_cons_of_mem B hX)]
        ring
    exact haux blocks fun B hB => (hbl B hB).1
  have hlen_sum : blocks.length * s + rem.card = n := by
    have h := hlen_big
    simp only [bigList, List.length_append, hlen_blocks, hlen_sort] at h
    exact h
  -- Define `x : ZMod n → ℕ` from `bigList`.
  let x : ZMod n → ℕ := fun v => bigList[v.val]'(hlen_big.symm ▸ ZMod.val_lt v)
  have hx_inj : Function.Injective x := by
    intro u v hEq
    have hidx : (⟨u.val, hlen_big.symm ▸ ZMod.val_lt u⟩ : Fin bigList.length) =
        ⟨v.val, hlen_big.symm ▸ ZMod.val_lt v⟩ :=
      List.nodup_iff_injective_getElem.1 hnodup_big hEq
    exact ZMod.val_injective n (congrArg Fin.val hidx)
  have hx_lt : ∀ v, x v < n := fun v => (hmem_big _).1 (List.getElem_mem _)
  -- Within block `p < blocks.length`, positions `p * s + r` (`r < s`) read `sortBlock blocks[p]`.
  have hget_block : ∀ (p : ℕ) (hp : p < blocks.length) (r : ℕ) (hr : r < s),
      bigList[p * s + r]'(by
        have h1 : (p + 1) * s ≤ blocks.length * s := Nat.mul_le_mul_right s hp
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega) =
        (sortBlock blocks[p])[r]'(by
          rw [hlen_sort, (hbl blocks[p] (List.getElem_mem hp)).1]; exact hr) := by
    have haux : ∀ (l : List (Finset ℕ)) (hl : ∀ B ∈ l, B.card = s) (p : ℕ) (hp : p < l.length)
        (r : ℕ) (hr : r < s),
        ((l.map sortBlock).flatten ++ sortBlock rem)[p * s + r]'(by
          have hfl : (l.map sortBlock).flatten.length = l.length * s := by
            clear hp
            induction l with
            | nil => simp
            | cons B Bs ihBs =>
              simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
                hlen_sort, hl B (List.mem_cons_self ..),
                ihBs fun X hX => hl X (List.mem_cons_of_mem B hX)]
              ring
          have h1 : p * s + r < l.length * s := by
            have : (p + 1) * s ≤ l.length * s := Nat.mul_le_mul_right s hp
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          simp only [List.length_append, hfl]; omega) =
        (sortBlock l[p])[r]'(by rw [hlen_sort, hl l[p] (List.getElem_mem hp)]; exact hr) := by
      intro l
      induction l with
      | nil => intro _ p hp; cases hp
      | cons B Bs ihBs =>
        intro hl p hp r hr
        cases p with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.map_cons, List.flatten_cons,
            List.append_assoc, List.getElem_cons_zero]
          rw [List.getElem_append_left (by rw [hlen_sort, hl B (List.mem_cons_self ..)]; exact hr)]
        | succ p' =>
          simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.getElem_cons_succ]
          have hBlen : (sortBlock B).length = s := by
            rw [hlen_sort, hl B (List.mem_cons_self ..)]
          have hge_s : (sortBlock B).length ≤ (p' + 1) * s + r := by
            rw [hBlen, Nat.add_mul, Nat.one_mul]; omega
          rw [List.getElem_append_right hge_s]
          have hsub : (p' + 1) * s + r - (sortBlock B).length = p' * s + r := by
            rw [hBlen, Nat.add_mul, Nat.one_mul]; omega
          simp only [hsub]
          exact ihBs (fun X hX => hl X (List.mem_cons_of_mem B hX)) p' (by simpa using hp) r hr
    exact haux blocks fun B hB => (hbl B hB).1
  -- Step 4: Every interior vertex `v` of every block outputs `false`.
  have hinterior_false : ∀ (p : ℕ) (hp : p < blocks.length) (r : ℕ),
      t ≤ r → r + t < s →
      A.run x t (((p * s + r : ℕ) : ZMod n)) = false := by
    intro p hp r hrt hrhi
    let B := blocks[p]
    have hB_card : B.card = s := (hbl B (List.getElem_mem hp)).1
    have hB_false := (hbl B (List.getElem_mem hp)).2
    have hB_sorted : (sortBlock B).Pairwise (· < ·) := by
      have hle : (sortBlock B).Pairwise (· ≤ ·) := Finset.pairwise_sort B (· ≤ ·)
      have hnd : (sortBlock B).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.1 (hnodup_sort B)
      rw [List.pairwise_iff_getElem] at hle hnd ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)
    let a : Fin (2 * t + 1) → ℕ := fun i =>
      (sortBlock B)[r - t + i.1]'(by rw [hlen_sort, hB_card]; omega)
    have ha_mono : StrictMono a := fun i j hij =>
      (List.pairwise_iff_getElem.1 hB_sorted) _ _ _ _ (by omega)
    have ha_mem : ∀ i, a i ∈ B := fun i => (hmem_sort B _).1 (List.getElem_mem _)
    have hwin_eq : ∀ j : ℤ, -(t : ℤ) ≤ j → j ≤ t →
        window x ((p * s + r : ℕ) : ZMod n) j = a (Fin.clamp (j + t).toNat (2 * t)) := by
      intro j hj₁ hj₂
      obtain ⟨u, hu⟩ : ∃ u : ℕ, j + t = u := ⟨(j + t).toNat, by omega⟩
      have hu2 : u ≤ 2 * t := by omega
      have hcl : (Fin.clamp (j + t).toNat (2 * t) : ℕ) = u := by
        simp only [Fin.coe_clamp, hu, Int.toNat_natCast]; omega
      have hpos_lt : p * s + (r - t + u) < n := by
        have h1 : (p + 1) * s ≤ blocks.length * s := Nat.mul_le_mul_right s hp
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hz_eq : ((p * s + r : ℕ) : ZMod n) + (j : ZMod n) =
          ((p * s + (r - t + u) : ℕ) : ZMod n) := by
        have hjm : (j : ZMod n) + (t : ZMod n) = (u : ZMod n) := by
          simpa using congrArg (Int.cast : ℤ → ZMod n) hu
        have hr_eq : p * s + r = p * s + (r - t) + t := by omega
        rw [hr_eq]
        push_cast
        calc
          (p : ZMod n) * (s : ZMod n) + ((r - t : ℕ) : ZMod n) + (t : ZMod n) + (j : ZMod n)
            = (p : ZMod n) * (s : ZMod n) + ((r - t : ℕ) : ZMod n) +
                ((j : ZMod n) + (t : ZMod n)) := by ring
          _ = (p : ZMod n) * (s : ZMod n) + ((r - t : ℕ) : ZMod n) + (u : ZMod n) := by rw [hjm]
          _ = (p : ZMod n) * (s : ZMod n) + (((r - t : ℕ) : ZMod n) + (u : ZMod n)) := by ring
      simp only [window, hz_eq, x, ZMod.val_natCast, Nat.mod_eq_of_lt hpos_lt]
      rw [hget_block p hp (r - t + u) (by omega)]
      simp only [a, hcl]
      rfl
    rw [A.run_eq_apply x t]
    have hF_eq : F.apply x ((p * s + r : ℕ) : ZMod n) = f a :=
      F.toFun_congr hwin_eq
    rw [hF_eq]
    exact hB_false a ha_mono ha_mem
  -- Step 5: Count vertices NOT in the interior of any block.
  let Iset : Finset (ZMod n) := Finset.univ.filter fun v => A.run x t v = true
  let goodPos : Finset (ZMod n) :=
    Finset.univ.filter fun v : ZMod n =>
      v.val < blocks.length * s ∧ t ≤ v.val % s ∧ v.val % s + t < s
  have hdisj_IG : Disjoint Iset goodPos := by
    rw [Finset.disjoint_left]
    intro v hvI hvG
    have htrue : A.run x t v = true := (Finset.mem_filter.1 hvI).2
    obtain ⟨hlt, hge_t, hlt_s⟩ := (Finset.mem_filter.1 hvG).2
    have hp : v.val / s < blocks.length := (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
    have hv_eq : ((v.val / s * s + v.val % s : ℕ) : ZMod n) = v := by
      have hdiv := Nat.div_add_mod v.val s
      rw [mul_comm] at hdiv
      rw [hdiv, ZMod.natCast_zmod_val]
    have hfalse := hinterior_false (v.val / s) hp (v.val % s) hge_t hlt_s
    rw [hv_eq, htrue] at hfalse
    exact Bool.noConfusion hfalse
  have hgood_card : goodPos.card = blocks.length * (s - 2 * t) := by
    let embFun : Fin blocks.length × Fin (s - 2 * t) → ZMod n :=
      fun pr => ((pr.1.1 * s + (t + pr.2.1) : ℕ) : ZMod n)
    have hemb_inj : Function.Injective embFun := by
      intro a b hEq
      have ha_lt : a.1.1 * s + (t + a.2.1) < n := by
        have h1 : (a.1.1 + 1) * s ≤ blocks.length * s := Nat.mul_le_mul_right s a.1.2
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hb_lt : b.1.1 * s + (t + b.2.1) < n := by
        have h1 : (b.1.1 + 1) * s ≤ blocks.length * s := Nat.mul_le_mul_right s b.1.2
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hv := congrArg ZMod.val hEq
      simp only [embFun, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hv
      have ha_r : t + a.2.1 < s := by have := a.2.2; omega
      have hb_r : t + b.2.1 < s := by have := b.2.2; omega
      have hq1 : (a.1.1 * s + (t + a.2.1)) / s = a.1.1 := by
        rw [Nat.mul_comm _ s, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha_r, Nat.add_zero]
      have hq2 : (b.1.1 * s + (t + b.2.1)) / s = b.1.1 := by
        rw [Nat.mul_comm _ s, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb_r, Nat.add_zero]
      have h1 : a.1.1 = b.1.1 := by rw [← hq1, ← hq2, hv]
      have h2 : a.2.1 = b.2.1 := by rw [h1] at hv; omega
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    let emb : (Fin blocks.length × Fin (s - 2 * t)) ↪ ZMod n := ⟨embFun, hemb_inj⟩
    have hgood_eq : goodPos = Finset.univ.map emb := by
      ext v
      simp only [goodPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨hlt, hge_t, hlt_s⟩
        have hp : v.val / s < blocks.length := (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
        refine ⟨(⟨v.val / s, hp⟩, ⟨v.val % s - t, by omega⟩), ?_⟩
        change (((v.val / s * s + (t + (v.val % s - t)) : ℕ) : ZMod n)) = v
        have hdiv := Nat.div_add_mod v.val s
        rw [mul_comm] at hdiv
        have heq : v.val / s * s + (t + (v.val % s - t)) = v.val := by omega
        rw [heq, ZMod.natCast_zmod_val]
      · rintro ⟨⟨p, r⟩, rfl⟩
        change (((p.1 * s + (t + r.1) : ℕ) : ZMod n)).val < blocks.length * s ∧
          t ≤ (((p.1 * s + (t + r.1) : ℕ) : ZMod n)).val % s ∧
          (((p.1 * s + (t + r.1) : ℕ) : ZMod n)).val % s + t < s
        have hlt_blk : p.1 * s + (t + r.1) < blocks.length * s := by
          have h1 : (p.1 + 1) * s ≤ blocks.length * s := Nat.mul_le_mul_right s p.2
          rw [Nat.add_mul, Nat.one_mul] at h1; have := r.2; omega
        have hlt_n : p.1 * s + (t + r.1) < n := by omega
        have hval : (((p.1 * s + (t + r.1) : ℕ) : ZMod n)).val = p.1 * s + (t + r.1) := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_n]
        have hmod : (p.1 * s + (t + r.1)) % s = t + r.1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := r.2; omega)]
        rw [hval, hmod]
        exact ⟨hlt_blk, by omega, by have := r.2; omega⟩
    rw [hgood_eq, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  have hI_le : Iset.card ≤ blocks.length * (2 * t) + rem.card := by
    have hsum_le : Iset.card + goodPos.card ≤ n := by
      have h1 := Finset.card_union_of_disjoint hdisj_IG
      have h2 : (Iset ∪ goodPos).card ≤ (Finset.univ : Finset (ZMod n)).card :=
        Finset.card_le_univ _
      rw [Finset.card_univ, ZMod.card n] at h2
      omega
    rw [hgood_card] at hsum_le
    have hsplit : blocks.length * (s - 2 * t) + blocks.length * (2 * t) = blocks.length * s := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  -- Relate `Iset.card` to the `Fin n` filtered count in `FindsCycleIndepSet`.
  have hI_card_eq : (Finset.univ.filter fun i : Fin n => A.run x t (i : ZMod n) = true).card =
      Iset.card := by
    let embFin : Fin n ↪ ZMod n :=
      ⟨fun i => (i.1 : ZMod n), fun a b hEq => Fin.ext (by
        have := congrArg ZMod.val hEq
        simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] using this)⟩
    have hmap : Iset = (Finset.univ.filter fun i : Fin n =>
        A.run x t (i : ZMod n) = true).map embFin := by
      ext v
      simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hv
        refine ⟨⟨v.val, ZMod.val_lt v⟩, ?_, ?_⟩
        · simpa [ZMod.natCast_zmod_val] using hv
        · change ((v.val : ℕ) : ZMod n) = v
          exact ZMod.natCast_zmod_val v
      · rintro ⟨i, hi, rfl⟩
        exact hi
    rw [hmap, Finset.card_map]
  -- Contradiction with `n ≤ k * Iset.card`.
  have hI_ge : n ≤ k * Iset.card := hI_card_eq ▸ (hA x hx_inj hx_lt).2
  have h1 : 2 * k * (blocks.length * (2 * t)) ≤ blocks.length * s := by
    have h4kt : 4 * k * t ≤ s := by dsimp only [s]; omega
    calc
      2 * k * (blocks.length * (2 * t)) = blocks.length * (4 * k * t) := by ring
      _ ≤ blocks.length * s := Nat.mul_le_mul_left _ h4kt
  have h2 : 2 * k * rem.card < 2 * k * ramseyBound (2 * t + 1) s (2 * t + 2) :=
    Nat.mul_lt_mul_of_pos_left hrem_lt (by omega)
  have h3 : 2 * n ≤ 2 * k * Iset.card := by
    have := Nat.mul_le_mul_left 2 hI_ge
    linarith
  have h4 : 2 * k * Iset.card ≤ 2 * k * (blocks.length * (2 * t)) + 2 * k * rem.card := by
    have := Nat.mul_le_mul_left (2 * k) hI_le
    linarith
  omega

/-- **Explicit `log*` Form of the `CzygrinowHW08` / `LenzenW08` Lower Bound (`main.tex:662-665`)**:
any `t`-round (`t ≥ 1`) deterministic `LOCAL` algorithm finding an independent set of size at
least `n / k` (`k ≥ 1`, `n ≥ 2`) on all oriented `n`-cycles satisfies
`Nat.logStar n ≤ 8 * t + 8 + Nat.logStar (4 * k * t + 4 * t + 4)`. -/
theorem czygrinow_hw_logStar_le {S : Type*} {A : Algorithm ℕ S Bool} {n t k : ℕ}
    (ht : 1 ≤ t) (hk : 1 ≤ k) (hn : 2 ≤ n) (hA : FindsCycleIndepSet A n t k) :
    Nat.logStar n ≤ 8 * t + 8 + Nat.logStar (4 * k * t + 4 * t + 4) := by
  have hfin := czygrinow_hw_finite_bound ht hk hn hA
  let B := ramseyBound (2 * t + 1) (4 * k * t + 2 * t + 2) (2 * t + 2)
  change n < 2 * k * B at hfin
  have hB_ge : 2 * k ≤ B := by
    have hmono : ∀ m a b, a + b ≤ ramseyBound m a b := by
      intro m a b
      induction m with
      | zero => simp [ramseyBound]
      | succ m ih =>
        cases m with
        | zero => simp [ramseyBound]
        | succ m' =>
          change a + b ≤ 2 ^ (2 ^ (ramseyBound (m' + 1) a b + 3))
          have h1 : ramseyBound (m' + 1) a b + 3 < 2 ^ (ramseyBound (m' + 1) a b + 3) :=
            Nat.lt_two_pow_self
          have h2 : 2 ^ (ramseyBound (m' + 1) a b + 3) <
              2 ^ (2 ^ (ramseyBound (m' + 1) a b + 3)) := Nat.lt_two_pow_self
          omega
    have := hmono (2 * t + 1) (4 * k * t + 2 * t + 2) (2 * t + 2)
    change 4 * k * t + 2 * t + 2 + (2 * t + 2) ≤ B at this
    nlinarith
  have hn_le : n ≤ 2 ^ (2 ^ B) := by
    have hsq : 2 * k * B ≤ B * B := Nat.mul_le_mul_right B hB_ge
    have hB_sq : B * B ≤ 2 ^ (2 ^ B) := by
      have h1 : B + B ≤ 2 ^ B := by
        have haux : ∀ y, 2 ≤ y → y + y ≤ 2 ^ y := by
          intro y hy
          induction y with
          | zero => omega
          | succ y ihy =>
            by_cases h2 : y = 1
            · subst h2; decide
            · have := ihy (by omega); rw [pow_succ]; omega
        exact haux B (by omega)
      have h2 : B * B ≤ 2 ^ B * 2 ^ B :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      have h3 : 2 ^ B * 2 ^ B = 2 ^ (B + B) := (pow_add 2 B B).symm
      exact h2.trans (h3.le.trans (Nat.pow_le_pow_right (by decide) h1))
    omega
  have hls1 : Nat.logStar n ≤ Nat.logStar B + 2 :=
    (Nat.logStar_mono hn_le).trans ((logStar_two_pow_le _).trans
      (Nat.add_le_add_right (logStar_two_pow_le B) 1))
  have hls2 : Nat.logStar B ≤ 4 * (2 * t + 1) + Nat.logStar (4 * k * t + 4 * t + 4) := by
    have h := logStar_ramseyBound_le (2 * t + 1) (4 * k * t + 2 * t + 2) (2 * t + 2)
    have hsum : (4 * k * t + 2 * t + 2) + (2 * t + 2) = 4 * k * t + 4 * t + 4 := by ring
    rw [hsum] at h
    exact h
  omega

/-- **Lemma (`[CzygrinowHW08]`, `main.tex:662-665`)**:
for any constant `c ≥ 1`, there is no family of deterministic `LOCAL` algorithms on oriented
`n`-cycles running in `t(n) = o(log* n)` rounds (specifically `16 * t(n) + 20 ≤ log* n` for all
sufficiently large `n`) that finds an independent set of size at least `n / (c * log* n)` for all
large `n`. -/
theorem czygrinow_hw_lower_bound {S : ℕ → Type*} (c : ℕ) (hc : 1 ≤ c)
    (t : ℕ → ℕ) (ht_pos : ∀ n, 1 ≤ t n)
    (ht_small : ∃ N₀, ∀ n ≥ N₀, 16 * t n + 20 ≤ Nat.logStar n) :
    ¬ (∃ (N₁ : ℕ) (A : ∀ n, Algorithm ℕ (S n) Bool),
      ∀ n ≥ N₁, FindsCycleIndepSet (A n) n (t n) (c * Nat.logStar n)) := by
  obtain ⟨N₀, ht_sub⟩ := ht_small
  rintro ⟨N₁, A, hA⟩
  let m := max (max N₀ N₁) (16 * c + 40)
  let n := Nat.twoTower (m + 40)
  have hlogStar_twoTower : ∀ j, Nat.logStar (Nat.twoTower j) = j := by
    intro j
    apply le_antisymm
    · exact Nat.logStar_le_iff.2 le_rfl
    · by_contra hlt
      have hle : Nat.logStar (Nat.twoTower j) + 1 ≤ j := Nat.lt_of_not_ge hlt
      have h1 : Nat.twoTower j ≤ Nat.twoTower (Nat.logStar (Nat.twoTower j)) :=
        Nat.le_twoTower_logStar _
      have h2 : Nat.twoTower (Nat.logStar (Nat.twoTower j)) <
          Nat.twoTower (Nat.logStar (Nat.twoTower j) + 1) := by
        change Nat.twoTower _ < 2 ^ Nat.twoTower _
        exact Nat.lt_two_pow_self
      have h3 : ∀ a b, a ≤ b → Nat.twoTower a ≤ Nat.twoTower b := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction d with
        | zero => exact le_rfl
        | succ d ihd => exact ihd.trans Nat.lt_two_pow_self.le
      have := h3 _ _ hle
      omega
  have hn_ls : Nat.logStar n = m + 40 := hlogStar_twoTower (m + 40)
  have hm_le_n : m + 40 ≤ n := by
    have hlt := Nat.lt_twoTower (m + 40)
    omega
  have hn_ge0 : N₀ ≤ n := by omega
  have hn_ge1 : N₁ ≤ n := by omega
  have hn_ge2 : 2 ≤ n := by omega
  have ht_bd := ht_sub n hn_ge0
  have hck_ge1 : 1 ≤ c * Nat.logStar n := by
    have hls_pos : 1 ≤ Nat.logStar n := by omega
    exact Nat.mul_pos hc hls_pos
  have hls_le := czygrinow_hw_logStar_le (ht_pos n) hck_ge1 hn_ge2 (hA n hn_ge1)
  have hval_le : 4 * (c * Nat.logStar n) * t n + 4 * t n + 4 ≤ Nat.twoTower 4 + (m + 40) ^ 4 := by
    have htn : t n ≤ m + 40 := by omega
    have hc_le : c ≤ m := by omega
    have h1 : 4 * (c * (m + 40)) * t n + 4 * t n + 4 ≤ 4 * (m + 40) ^ 3 + 4 * (m + 40) + 4 := by
      have hcm : c * (m + 40) ≤ (m + 40) * (m + 40) := Nat.mul_le_mul_right _ (by omega)
      have hcmt : c * (m + 40) * t n ≤ (m + 40) ^ 3 := by
        have := Nat.mul_le_mul hcm htn
        linarith [show (m + 40) * (m + 40) * (m + 40) = (m + 40) ^ 3 by ring]
      have h4 := Nat.mul_le_mul_left 4 hcmt
      linarith [show 4 * (c * (m + 40)) * t n = 4 * (c * (m + 40) * t n) by ring]
    have h2 : 4 * (m + 40) ^ 3 + 4 * (m + 40) + 4 ≤ (m + 40) ^ 4 := by
      have hm40 : 40 ≤ m + 40 := by omega
      have h3_ge : 4 * (m + 40) + 4 ≤ (m + 40) ^ 3 := by
        nlinarith [show (m + 40) ^ 3 = (m + 40) * (m + 40) * (m + 40) by ring]
      have h4_ge : 5 * (m + 40) ^ 3 ≤ (m + 40) ^ 4 := by
        nlinarith [show (m + 40) ^ 4 = (m + 40) * (m + 40) ^ 3 by ring]
      omega
    rw [hn_ls]
    omega
  have hls_small : Nat.logStar (4 * (c * Nat.logStar n) * t n + 4 * t n + 4) ≤
      Nat.logStar (m + 40) + 4 := by
    have hle_pow : Nat.twoTower 4 + (m + 40) ^ 4 ≤ 2 ^ (2 ^ (m + 40)) := by
      have hpow4 : ∀ y, 40 ≤ y → y ^ 4 + 65536 ≤ 2 ^ y := by
        intro y hy
        have hbase : 40 ^ 4 + 65536 ≤ 2 ^ 40 := by decide
        have hstep : ∀ z, 40 ≤ z → z ^ 4 + 65536 ≤ 2 ^ z → (z + 1) ^ 4 + 65536 ≤ 2 ^ (z + 1) := by
          intro z hz ihz
          have h1 : (z + 1) ^ 4 ≤ 2 * z ^ 4 := by
            have : (z + 1) ^ 4 = z ^ 4 + 4 * z ^ 3 + 6 * z ^ 2 + 4 * z + 1 := by ring
            have hz2 : 6 * z ^ 2 ≤ z ^ 3 := by nlinarith
            have hz1 : 4 * z + 1 ≤ z ^ 3 := by nlinarith
            have hz3 : 6 * z ^ 3 ≤ z ^ 4 := by nlinarith
            omega
          rw [pow_succ 2 z]
          omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy
        clear hy
        induction d with
        | zero => exact hbase
        | succ d ihd => exact hstep (40 + d) (by omega) ihd
      have h4 : Nat.twoTower 4 = 65536 := by decide
      have h1 := hpow4 (m + 40) (by omega)
      have h2 : 2 ^ (m + 40) ≤ 2 ^ (2 ^ (m + 40)) :=
        Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le
      omega
    exact ((Nat.logStar_mono (hval_le.trans hle_pow)).trans
      (logStar_two_pow_le _)).trans (by have := logStar_two_pow_le (m + 40); omega)
  have hls_quarter : 4 * Nat.logStar (m + 40) ≤ m + 40 := by
    by_cases hk4 : Nat.logStar (m + 40) ≤ 4
    · omega
    · have hk5 : 5 ≤ Nat.logStar (m + 40) := by omega
      have hgt_tw : Nat.twoTower (Nat.logStar (m + 40) - 1) < m + 40 := by
        by_contra hle
        have hls_le' : Nat.logStar (m + 40) ≤ Nat.logStar (m + 40) - 1 :=
          Nat.logStar_le_iff.2 (le_of_not_gt hle)
        omega
      have htw_ge : ∀ j, 4 ≤ j → 4 * (j + 1) ≤ Nat.twoTower j := by
        intro j hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        clear hj
        induction d with
        | zero => decide
        | succ d ihd =>
          have h1 : Nat.twoTower (4 + d) * 2 ≤ 2 ^ Nat.twoTower (4 + d) := by
            have htw_pos : 4 ≤ Nat.twoTower (4 + d) := by omega
            have hpow2 : ∀ u, 4 ≤ u → 2 * u ≤ 2 ^ u := by
              intro u hu
              obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hu
              clear hu
              induction e with
              | zero => decide
              | succ e ihe => rw [← Nat.add_assoc, pow_succ 2 (4 + e)]; omega
            have := hpow2 (Nat.twoTower (4 + d)) htw_pos
            omega
          change 4 * (4 + d + 1 + 1) ≤ 2 ^ Nat.twoTower (4 + d)
          omega
      have h1 := htw_ge (Nat.logStar (m + 40) - 1) (by omega)
      omega
  omega

end OrientedCycleLowerBound

end Papers.arxiv_2402_09011
