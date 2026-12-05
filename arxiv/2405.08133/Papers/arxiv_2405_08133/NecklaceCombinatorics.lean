module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Necklace
public import Papers.arxiv_2405_08133.Defs

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Combinatorial Generating Function and Critical-Point Setup for Necklaces (`eg:Necklace`)

Formalizes Example `eg:Necklace` of `arXiv:2405.08133` under standard Lean axioms: Burnside
enumeration of no-adjacent-white binary necklaces, bivariate generating function `N(x, y)`, joint
analyticity, combinatorial transfer `[x^r y^s] N(x, y)`, critical-point verification for `H₁`,
and exponential dominance of the `k ≥ 2` tail.

## Main declarations

- `NoAdjWhiteWord`, `NoAdjWhiteNecklaceProp`, `NoAdjWhiteNecklace`, `card_noAdjWhiteWord_mul`,
  `card_noAdjWhiteNecklace_eq_sum`, `card_noAdjWhiteNecklace_five_two`,
  `card_noAdjWhiteNecklace_four_two`.
- `necklaceDenom`, `necklaceTerm`, `necklaceGF`, `necklaceTail`, `analyticOnNhd_necklaceGF`,
  `analyticOnNhd_necklaceTail`, `card_noAdjWhiteNecklace_eq_bivarCoeff`,
  `bivarCoeff_necklaceGF_eq_neg_logH_add_tail`.
- `necklaceCritP`, `necklaceCritQ`, `chi1_necklaceDenom`, `chi2_necklaceDenom`,
  `saddleM_necklaceDenom`, `neg_q_sq_mul_saddleM_necklaceDenom`,
  `smoothMinimalCritical_necklaceDenom`, `no_nonsmooth_critical_necklaceDenom`,
  `necklace_crit_growth_strict_max`, `exists_exp_bound_bivarCoeff_necklaceTail`.

## Source correspondence

- `\label{eg:Necklace}` and `\label{fig:Necklace}` (`FPSAC-Logarithmic-arXiv.tex`, L140–166).

## Formalization Notes

- For `s = 0, r ≥ 1`, there is one all-black necklace whereas `[x^r y^0] N(x, y) = 0`, matching
  the cycle-of-blocks construction (`s ≥ 1`); the counting identity is stated for `1 ≤ r, s`.
- Evaluating `-(q₁² M)` gives `(ℓ - 1)(ℓ - 2) / ℓ³` (`neg_q_sq_mul_saddleM_necklaceDenom`),
  matching the numerical check at `ℓ = 3, n = 75` while the printed displays contain a slip.
-/

public section

namespace Papers.arxiv_2405_08133

open Complex Filter MeasureTheory Metric Set Topology

/-! ### No-adjacent-white cyclic words and Burnside enumeration -/

/-- Binary word `v : Fin r → Bool` with `s` white (`true`) beads and no adjacent whites. -/
def NoAdjWhiteWord (r s : ℕ) (v : Fin r → Bool) : Prop :=
  (Finset.univ.filter fun i : Fin r ↦ v i = true).card = s ∧
    ∀ i : Fin r, v i = true → v ⟨(i.1 + 1) % r, Nat.mod_lt _ i.pos⟩ = false

theorem noAdjWhiteWord_def : NoAdjWhiteWord = fun (r s : ℕ) (v : Fin r → Bool) ↦
    (Finset.univ.filter fun i : Fin r ↦ v i = true).card = s ∧
      ∀ i : Fin r, v i = true → v ⟨(i.1 + 1) % r, Nat.mod_lt _ i.pos⟩ = false := by rfl

@[simp] theorem noAdjWhiteWord_iff (r s : ℕ) (v : Fin r → Bool) : NoAdjWhiteWord r s v ↔
    (Finset.univ.filter fun i : Fin r ↦ v i = true).card = s ∧
      ∀ i : Fin r, v i = true → v ⟨(i.1 + 1) % r, Nat.mod_lt _ i.pos⟩ = false := by rfl

/-- Decidability of `NoAdjWhiteWord r s`. -/
instance instDecidablePredNoAdjWhiteWord (r s : ℕ) : DecidablePred (NoAdjWhiteWord r s) :=
  fun v ↦ decidable_of_iff _ (noAdjWhiteWord_iff r s v).symm

/-- `NoAdjWhiteWord` is invariant under cyclic word rotation. -/
theorem noAdjWhiteWord_wordRotate_iff (r s k : ℕ) (v : Fin r → Bool) :
    NoAdjWhiteWord r s (wordRotate r k v) ↔ NoAdjWhiteWord r s v := by
  let σ := TauCeti.cyclicShiftPerm r; let π : Fin r ≃ Fin r := (σ ^ k).symm
  have hcomm : ∀ i : Fin r, π (σ i) = σ (π i) := fun i ↦ by
    simpa [π, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using
      Equiv.Perm.ext_iff.mp ((Commute.refl σ).pow_left k).inv_left.eq i
  have hcard : (Finset.univ.filter fun i : Fin r ↦ wordRotate r k v i = true).card =
      (Finset.univ.filter fun i : Fin r ↦ v i = true).card :=
    Finset.card_bij' (fun i _ ↦ π i) (fun j _ ↦ π.symm j)
      (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [wordRotate_apply, π, σ] using (Finset.mem_filter.mp hi).2⟩)
      (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [wordRotate_apply, π, σ] using (Finset.mem_filter.mp hj).2⟩)
      (fun i _ ↦ π.symm_apply_apply i) (fun j _ ↦ π.apply_symm_apply j)
  have hnext : ∀ i : Fin r, (⟨(i.1 + 1) % r, Nat.mod_lt _ i.pos⟩ : Fin r) = σ i := fun i ↦
    have : NeZero r := ⟨i.pos.ne'⟩; Fin.ext (TauCeti.cyclicShiftPerm_apply_val i).symm
  constructor <;> rintro ⟨hc, hadj⟩ <;> refine ⟨by omega, fun i hi ↦ ?_⟩
  · have h := hadj (π.symm i) (by simpa [wordRotate_apply, π, σ] using hi)
    rw [wordRotate_apply, hnext, hcomm] at h; simpa [hnext, π, σ] using h
  · rw [wordRotate_apply, hnext, hcomm, ← hnext]
    exact hadj (π i) (by simpa [wordRotate_apply, π, σ] using hi)

/-- Predicate stating that a binary necklace has `s` white beads and no adjacent white beads. -/
def NoAdjWhiteNecklaceProp (r s : ℕ) (c : Necklace Bool r) : Prop :=
  ∃ v : Fin r → Bool, Necklace.mk v = c ∧ NoAdjWhiteWord r s v

theorem noAdjWhiteNecklaceProp_def : NoAdjWhiteNecklaceProp = fun (r s : ℕ) (c : Necklace Bool r) ↦
    ∃ v : Fin r → Bool, Necklace.mk v = c ∧ NoAdjWhiteWord r s v := by rfl

@[simp] theorem noAdjWhiteNecklaceProp_mk (r s : ℕ) (v : Fin r → Bool) :
    NoAdjWhiteNecklaceProp r s (Necklace.mk v) ↔ NoAdjWhiteWord r s v := by
  refine ⟨fun ⟨w, hmk, hw⟩ ↦ ?_, fun hv ↦ ⟨v, rfl, hv⟩⟩
  rcases Necklace.mk_eq_mk_iff.mp hmk with ⟨k, rfl⟩
  exact (noAdjWhiteWord_wordRotate_iff r s k w).mpr hw

/-- Binary necklaces of length `r` with `s` white (`true`) beads and no adjacent white beads. -/
def NoAdjWhiteNecklace (r s : ℕ) : Type :=
  {c : Necklace Bool r // NoAdjWhiteNecklaceProp r s c}

theorem noAdjWhiteNecklace_def (r s : ℕ) :
    NoAdjWhiteNecklace r s = {c : Necklace Bool r // NoAdjWhiteNecklaceProp r s c} := by rfl

/-- `Fintype` instance on `NoAdjWhiteNecklace r s`. -/
noncomputable instance instFintypeNoAdjWhiteNecklace (r s : ℕ) :
    Fintype (NoAdjWhiteNecklace r s) := by
  classical
  rw [noAdjWhiteNecklace_def]; exact inferInstance

private def linSet (n m : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range n).powersetCard m).filter fun S ↦ ∀ x ∈ S, x + 1 ∉ S

private theorem card_linSet (n m : ℕ) : (linSet n m).card = (n + 1 - m).choose m := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih => match n with
    | 0 => match m with | 0 => decide | _ + 1 => simp [linSet]
    | 1 => match m with
      | 0 => decide | 1 => decide | _ + 2 => simp [linSet, Nat.choose_eq_zero_of_lt]
    | n + 2 =>
      rw [← Finset.card_filter_add_card_filter_not (p := fun S : Finset ℕ ↦ n + 1 ∉ S)]
      have hA : (linSet (n + 2) m).filter (fun S ↦ n + 1 ∉ S) = linSet (n + 1) m := by
        ext S; simp only [linSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_range]
        exact ⟨fun ⟨⟨⟨hs, hc⟩, ha⟩, hn⟩ ↦ ⟨⟨fun x hx ↦ by
            have := hs hx; have : x ≠ n + 1 := fun h ↦ hn (h ▸ hx); omega, hc⟩, ha⟩,
          fun ⟨⟨hs, hc⟩, ha⟩ ↦ ⟨⟨⟨fun x hx ↦ by have := hs hx; omega, hc⟩, ha⟩,
            fun h ↦ by have := hs h; omega⟩⟩
      rw [hA, ih (n + 1) (by omega) m]
      cases m with
      | zero => simp [linSet]
      | succ m =>
        have hB : ((linSet (n + 2) (m + 1)).filter fun S ↦ ¬n + 1 ∉ S) =
            (linSet n m).image (insert (n + 1)) := by
          ext S; simp only [linSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
            Finset.subset_iff, Finset.mem_range, not_not]
          refine ⟨fun ⟨⟨⟨hs, hc⟩, ha⟩, hm⟩ ↦ ⟨S.erase (n + 1), ⟨⟨fun x hx ↦ by
              have := hs (Finset.mem_of_mem_erase hx); have := (Finset.mem_erase.mp hx).1
              have : x ≠ n := fun h ↦ ha x (Finset.mem_of_mem_erase hx) (h ▸ hm); omega,
            by rw [Finset.card_erase_of_mem hm, hc]; omega⟩, fun x hx hx1 ↦
              ha x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hx1)⟩,
            Finset.insert_erase hm⟩, fun ⟨T, ⟨⟨hs, hc⟩, ha⟩, hTS⟩ ↦ ?_⟩
          subst hTS; have hn : n + 1 ∉ T := fun h ↦ by have := hs h; omega
          refine ⟨⟨⟨fun x hx ↦ by rcases Finset.mem_insert.mp hx with rfl | h <;>
              [omega; (have := hs h; omega)], by rw [Finset.card_insert_of_notMem hn, hc]⟩,
            fun x hx hx1 ↦ ?_⟩, Finset.mem_insert_self _ _⟩
          rcases Finset.mem_insert.mp hx with rfl | hxT <;>
            rcases Finset.mem_insert.mp hx1 with h1 | h1 <;>
            first | omega | (have := hs h1; omega) | (have := hs hxT; omega) | exact ha x hxT h1
        rw [hB, Finset.card_image_of_injOn fun T₁ hT₁ T₂ hT₂ heq ↦ by
          have hnot : ∀ {T}, T ∈ linSet n m → n + 1 ∉ T := fun hT h ↦ by
            have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp
              (Finset.mem_filter.mp hT).1).1 h); omega
          rw [← Finset.erase_insert (hnot hT₁), heq, Finset.erase_insert (hnot hT₂)],
          ih n (by omega) m]
        by_cases hle : m ≤ n + 1
        · rw [show n + 2 + 1 - (m + 1) = (n + 1 - m) + 1 by omega,
            show n + 1 + 1 - (m + 1) = n + 1 - m by omega, Nat.choose_succ_succ, add_comm]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
            Nat.choose_eq_zero_of_lt (by omega)]

/-- Cyclic word count for no-adjacent-white binary words:
`m * #{v : Fin d → Bool | NoAdjWhiteWord d m v} = d * C(d - m - 1, m - 1)` when `2m ≤ d`. -/
theorem card_noAdjWhiteWord_mul {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    m * Fintype.card {v : Fin d → Bool // NoAdjWhiteWord d m v} =
      if 2 * m ≤ d then d * (d - m - 1).choose (m - 1) else 0 := by
  have hdbl : m * Fintype.card {v : Fin d → Bool // NoAdjWhiteWord d m v} =
      d * Fintype.card {v : Fin d → Bool // NoAdjWhiteWord d m v ∧ v ⟨0, by omega⟩ = true} := by
    have : NeZero d := ⟨by omega⟩; let h0 : Fin d := ⟨0, by omega⟩
    let P := {p : {v : Fin d → Bool // NoAdjWhiteWord d m v} × Fin d // p.1.1 p.2 = true}
    have h1 : Fintype.card P = m * Fintype.card {v : Fin d → Bool // NoAdjWhiteWord d m v} := by
      rw [Fintype.card_subtype, ← mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        ← Finset.sum_congr rfl fun v _ ↦ v.2.1, ← Finset.card_sigma]
      exact Finset.card_bij' (fun p _ ↦ ⟨p.1, p.2⟩) (fun s _ ↦ (s.1, s.2))
        (fun _ hp ↦ by simpa using hp) (fun _ hs ↦ by simpa using hs)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hpow : ∀ k : ℕ, ((TauCeti.cyclicShiftPerm d) ^ k) h0 = ⟨k % d, Nat.mod_lt _ (by omega)⟩ :=
      fun k ↦ by induction k with
        | zero => exact Fin.ext (by simp [h0])
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]; apply Fin.ext
          rw [TauCeti.cyclicShiftPerm_apply_val]; dsimp; rw [Nat.mod_add_mod]
    have hrot_i : ∀ (i : Fin d) (v : Fin d → Bool), wordRotate d i.1 v i = v h0 := fun i v ↦ by
      have hi : ((TauCeti.cyclicShiftPerm d) ^ i.1) h0 = i := by
        rw [hpow]; exact Fin.ext (Nat.mod_eq_of_lt i.2)
      rw [wordRotate_apply]; congr 1; exact (Equiv.symm_apply_eq _).mpr hi.symm
    have hrinv : ∀ {a b : ℕ}, a + b = d → ∀ v : Fin d → Bool,
        wordRotate d a (wordRotate d b v) = v :=
      fun h v ↦ by rw [← wordRotate_add, h, wordRotate_self]
    rw [← h1, show d * Fintype.card {v : Fin d → Bool // NoAdjWhiteWord d m v ∧ v h0 = true} =
        Fintype.card (Fin d × {v : Fin d → Bool // NoAdjWhiteWord d m v ∧ v h0 = true}) by
      rw [Fintype.card_prod, Fintype.card_fin]]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨⟨v, hv⟩, i⟩, hvi⟩ ↦
          (i, ⟨wordRotate d (d - i.1) v, (noAdjWhiteWord_wordRotate_iff d m _ v).mpr hv,
            by rw [← hrot_i i (wordRotate d (d - i.1) v), hrinv (by omega)]; exact hvi⟩)
        invFun := fun ⟨i, ⟨v, hv, hv0⟩⟩ ↦
          ⟨⟨⟨wordRotate d i.1 v, (noAdjWhiteWord_wordRotate_iff d m _ v).mpr hv⟩, i⟩,
            by dsimp only; rw [hrot_i]; exact hv0⟩
        left_inv := fun ⟨⟨⟨v, _⟩, _⟩, _⟩ ↦
          Subtype.ext (Prod.ext (Subtype.ext (hrinv (by omega) v)) rfl)
        right_inv := fun ⟨_, ⟨v, _, _⟩⟩ ↦ Prod.ext rfl (Subtype.ext (hrinv (by omega) v)) }
  rw [hdbl]
  match d, hd with
  | 0, hd => omega
  | 1, _ =>
    have : IsEmpty {v : Fin 1 → Bool // NoAdjWhiteWord 1 m v ∧ v ⟨0, by omega⟩ = true} :=
      ⟨fun ⟨v, hv, hv0⟩ ↦ by
        have h := hv.2 ⟨0, by omega⟩ hv0
        rw [show (⟨(0 + 1) % 1, Nat.mod_lt _ (by omega)⟩ : Fin 1) = ⟨0, by omega⟩ from rfl,
          hv0] at h; cases h⟩
    rw [Fintype.card_eq_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ by omega]
  | 2, _ =>
    by_cases hm1 : m = 1
    · subst hm1
      have hcard : Fintype.card {v : Fin 2 → Bool //
          NoAdjWhiteWord 2 1 v ∧ v ⟨0, by omega⟩ = true} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨fun i ↦ decide (i.1 = 0), by decide, rfl⟩,
          fun ⟨v, hv, hv0⟩ ↦ Subtype.ext <| funext fun i ↦ by
            fin_cases i <;> [exact hv0; exact hv.2 ⟨0, by omega⟩ hv0]⟩
      rw [hcard]; simp
    · have : IsEmpty {v : Fin 2 → Bool // NoAdjWhiteWord 2 m v ∧ v ⟨0, by omega⟩ = true} :=
        ⟨fun ⟨v, hv, hv0⟩ ↦ by
          have hv1 : v 1 = false := hv.2 ⟨0, by omega⟩ hv0
          have hc := hv.1; rw [Finset.card_filter, Fin.sum_univ_two, show v 0 = true from hv0,
            hv1] at hc
          simp at hc; omega⟩
      rw [Fintype.card_eq_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ by omega]
  | n + 3, _ =>
    let h0 : Fin (n + 3) := ⟨0, by omega⟩
    let toS : (Fin (n + 3) → Bool) → Finset ℕ := fun v ↦
      (Finset.univ.filter fun k : Fin n ↦ v ⟨k.1 + 2, by omega⟩ = true).image Fin.val
    let ofS : Finset ℕ → (Fin (n + 3) → Bool) := fun S i ↦ decide (i.1 = 0 ∨ 2 ≤ i.1 ∧ i.1 - 2 ∈ S)
    have hcard_eq : ∀ v : Fin (n + 3) → Bool, v h0 = true → v ⟨1, by omega⟩ = false →
        v ⟨n + 2, by omega⟩ = false →
        (Finset.univ.filter fun i : Fin (n + 3) ↦ v i = true).card = (toS v).card + 1 :=
      fun v hv0 hv1 hv_last ↦ by
        have hsp : (Finset.univ.filter fun i : Fin (n + 3) ↦ v i = true) =
            insert h0 ((Finset.univ.filter fun k : Fin n ↦ v ⟨k.1 + 2, by omega⟩ = true).image
              fun k ↦ ⟨k.1 + 2, by omega⟩) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          refine ⟨fun hvi ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hv0) fun ⟨k, hk, hki⟩ ↦ hki ▸ hk⟩
          by_cases h0i : i.1 = 0; · exact Or.inl (Fin.ext h0i)
          by_cases h1i : i.1 = 1
          · rw [show i = ⟨1, by omega⟩ from Fin.ext h1i, hv1] at hvi; cases hvi
          by_cases hni : i.1 = n + 2
          · rw [show i = ⟨n + 2, by omega⟩ from Fin.ext hni, hv_last] at hvi; cases hvi
          refine Or.inr ⟨⟨i.1 - 2, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          rwa [show (⟨i.1 - 2 + 2, by omega⟩ : Fin (n + 3)) = i from Fin.ext (by dsimp; omega)]
        rw [hsp, Finset.card_insert_of_notMem (by simp [h0]), Finset.card_image_of_injective _
          (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
        dsimp [toS]; rw [Finset.card_image_of_injective _ Fin.val_injective]
    have hv_ends : ∀ v : Fin (n + 3) → Bool, NoAdjWhiteWord (n + 3) m v → v h0 = true →
        v ⟨1, by omega⟩ = false ∧ v ⟨n + 2, by omega⟩ = false := fun v hv hv0 ↦ by
      refine ⟨hv.2 h0 hv0, ?_⟩
      cases h' : v ⟨n + 2, by omega⟩ with
      | false => rfl
      | true =>
        have h := hv.2 ⟨n + 2, by omega⟩ h'
        rw [show (⟨(n + 2 + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩ : Fin (n + 3)) = h0 from
          Fin.ext (by simp [h0]), hv0] at h; cases h
    have hto_of : ∀ S ∈ linSet n (m - 1), toS (ofS S) = S := fun S hS ↦ by
      simp only [linSet, Finset.mem_filter, Finset.mem_powersetCard] at hS
      ext k; simp only [toS, ofS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      exact ⟨fun ⟨j, hj, hjk⟩ ↦ hj.elim (by omega) (fun ⟨_, h⟩ ↦ by simpa [← hjk] using h),
        fun hk ↦ ⟨⟨k, Finset.mem_range.mp (hS.1.1 hk)⟩, Or.inr ⟨by omega, by simpa using hk⟩, rfl⟩⟩
    have hbij : Fintype.card {v : Fin (n + 3) → Bool // NoAdjWhiteWord (n + 3) m v ∧ v h0 = true} =
        (linSet n (m - 1)).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij' (fun v _ ↦ toS v) (fun S _ ↦ ofS S) (fun v hv ↦ ?_) (fun S hS ↦ ?_)
        (fun v hv ↦ funext fun i ↦ ?_) hto_of
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨hv1, hv_last⟩ := hv_ends v hv.1 hv.2
        have hcard := (hcard_eq v hv.2 hv1 hv_last).symm.trans hv.1.1
        rw [linSet, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨fun x hx ↦ ?_, by omega⟩, fun x hx hx1 ↦ ?_⟩
        · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact Finset.mem_range.mpr k.2
        · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          rcases Finset.mem_image.mp hx1 with ⟨k', hk', hkk'⟩
          have hf := hv.1.2 ⟨k.1 + 2, by omega⟩ (Finset.mem_filter.mp hk).2
          have hidx : (⟨(k.1 + 2 + 1) % (n + 3), Nat.mod_lt _ (by omega)⟩ : Fin (n + 3)) =
              ⟨k'.1 + 2, by omega⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hidx, (Finset.mem_filter.mp hk').2] at hf; cases hf
      · have hS' := hS; simp only [linSet, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_univ, true_and] at hS ⊢
        have hnS : n ∉ S := fun h ↦ by have := Finset.mem_range.mp (hS.1.1 h); omega
        refine ⟨⟨by rw [hcard_eq (ofS S) rfl (by simp [ofS]) (by simp [ofS, hnS]), hto_of S hS',
            hS.1.2]; omega, fun i hi ↦ ?_⟩, rfl⟩
        simp only [ofS, decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_and] at hi ⊢
        rcases hi with hi0 | ⟨h2, hiS⟩
        · simp [hi0, Nat.mod_eq_of_lt (by omega : 1 < n + 3)]
        · have := Finset.mem_range.mp (hS.1.1 hiS)
          rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < n + 3)]
          exact ⟨by omega, fun _ hm ↦ hS.2 (i.1 - 2) hiS
            (by rwa [show i.1 - 2 + 1 = i.1 + 1 - 2 by omega])⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨hv1, hv_last⟩ := hv_ends v hv.1 hv.2; dsimp only [ofS]
        by_cases h0i : i.1 = 0; · rw [show i = h0 from Fin.ext h0i, hv.2]; simp [h0]
        by_cases h1i : i.1 = 1; · rw [show i = ⟨1, by omega⟩ from Fin.ext h1i, hv1]; simp
        by_cases hni : i.1 = n + 2
        · have hnot : n ∉ toS v := fun h ↦ by rcases Finset.mem_image.mp h with ⟨k, _, hk⟩; omega
          rw [show i = ⟨n + 2, by omega⟩ from Fin.ext hni, hv_last]; simp [hnot]
        have hmem : (i.1 - 2 ∈ toS v) ↔ v i = true := by
          simp only [toS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨k, hk, hki⟩ ↦ by
              rwa [show i = ⟨k.1 + 2, by omega⟩ from Fin.ext (by dsimp; omega)],
            fun hvi ↦ ⟨⟨i.1 - 2, by omega⟩, by
              rwa [show (⟨i.1 - 2 + 2, by omega⟩ : Fin (n + 3)) = i from Fin.ext (by dsimp; omega)],
              rfl⟩⟩
        simp [h0i, show 2 ≤ i.1 by omega, hmem]
    rw [hbij, card_linSet, show n + 1 - (m - 1) = n + 3 - m - 1 by omega]
    split_ifs with hle; · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]

/-- Burnside enumeration formula for `NoAdjWhiteNecklace r s` (`1 ≤ r`, `1 ≤ s`). -/
theorem card_noAdjWhiteNecklace_eq_sum {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (Fintype.card (NoAdjWhiteNecklace r s) : ℂ) =
      ∑ k ∈ r.divisors, if k ∣ s ∧ 2 * s ≤ r then
        ((Nat.totient k : ℂ) / (k : ℂ)) *
          (((r / k - s / k - 1).choose (s / k - 1) : ℂ) / ((s / k : ℕ) : ℂ)) else 0 := by
  classical
  have : NeZero r := ⟨by omega⟩
  let G := Multiplicative (ZMod r); let X := {v : Fin r → Bool // NoAdjWhiteWord r s v}
  let _ : MulAction G (Fin r → Bool) := cyclicRotateMulAction Bool r
  let _ : MulAction G X :=
    { smul := fun g x ↦ ⟨g • x.1, by
        rw [cyclicRotateMulAction_smul]; exact (noAdjWhiteWord_wordRotate_iff r s _ x.1).mpr x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun g h x ↦ Subtype.ext (mul_smul g h x.1) }
  have horb : Fintype.card (NoAdjWhiteNecklace r s) =
      Fintype.card (MulAction.orbitRel.Quotient G X) := Fintype.card_congr
    { toFun := fun ⟨_, hc⟩ ↦ Quotient.mk _ ⟨hc.choose, hc.choose_spec.2⟩
      invFun := Quotient.lift (fun x : X ↦ ⟨Necklace.mk x.1,
        (noAdjWhiteNecklaceProp_mk r s x.1).mpr x.2⟩) (fun x y ⟨g, hg⟩ ↦ Subtype.ext <| by
          have hv : wordRotate r g.toAdd.val y.1 = x.1 := by
            have := congrArg Subtype.val hg; change g • y.1 = x.1 at this
            rwa [cyclicRotateMulAction_smul] at this
          dsimp; rw [← hv, Necklace.mk_wordRotate])
      left_inv := fun ⟨_, hc⟩ ↦ Subtype.ext hc.choose_spec.1
      right_inv := Quotient.ind fun x ↦ Quotient.sound <| by
        rcases Necklace.mk_eq_mk_iff.mp
          ((noAdjWhiteNecklaceProp_mk r s x.1).mpr x.2).choose_spec.1.symm with ⟨k, hk⟩
        refine ⟨Multiplicative.ofAdd (k : ZMod r), Subtype.ext ?_⟩
        change wordRotate r ((k : ZMod r).val) x.1 = _; rw [ZMod.val_natCast, wordRotate_mod, hk] }
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [← horb, Fintype.card_multiplicative, ZMod.card] at hburn
  have hfixed : ∀ i : ℕ, Fintype.card {x : X // wordRotate r i x.1 = x.1} =
      if (r / Nat.gcd r i) ∣ s then
        Fintype.card {w : Fin (Nat.gcd r i) → Bool //
          NoAdjWhiteWord (Nat.gcd r i) (s / (r / Nat.gcd r i)) w} else 0 := fun i ↦ by
    set d := Nat.gcd r i; set k := r / d
    have hd_dvd : d ∣ r := Nat.gcd_dvd_left r i
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left i (by omega)
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    have hpred : ∀ w : Fin d → Bool, NoAdjWhiteWord r s ((fixedByWordRotateEquiv Bool i).symm w).1 ↔
        k ∣ s ∧ NoAdjWhiteWord d (s / k) w := fun w ↦ by
      have hval := fixedByWordRotateEquiv_symm_apply (α := Bool) i w
      have hcnt : (Finset.univ.filter fun j : Fin r ↦
          ((fixedByWordRotateEquiv Bool i).symm w).1 j = true).card =
          k * (Finset.univ.filter fun b : Fin d ↦ w b = true).card := by
        simp_rw [hval]; rw [← Finset.card_fin k, ← Finset.card_product]
        have hrkd : r = k * d := (Nat.div_mul_cancel hd_dvd).symm
        exact Finset.card_bij' (fun j _ ↦ (⟨j.1 / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr
          (by have := j.2; nlinarith)⟩, ⟨j.1 % d, Nat.mod_lt _ hd_pos⟩))
          (fun p _ ↦ ⟨d * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; nlinarith⟩)
          (fun _ hj ↦ by simpa using hj) (fun p hp ↦ by
            simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
            convert hp using 2
            exact Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]))
          (fun j _ ↦ Fin.ext (Nat.div_add_mod j.1 d)) (fun p _ ↦ Prod.ext
            (Fin.ext (by dsimp; rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt p.2.2, add_zero]))
            (Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2])))
      have hadj : (∀ j : Fin r, ((fixedByWordRotateEquiv Bool i).symm w).1 j = true →
            ((fixedByWordRotateEquiv Bool i).symm w).1
              ⟨(j.1 + 1) % r, Nat.mod_lt _ j.pos⟩ = false) ↔
          (∀ b : Fin d, w b = true → w ⟨(b.1 + 1) % d, Nat.mod_lt _ b.pos⟩ = false) := by
        refine ⟨fun h b hb ↦ ?_, fun h j hj ↦ ?_⟩
        · have h1 := h ⟨b.1, b.2.trans_le (Nat.le_of_dvd (by omega) hd_dvd)⟩ (by
            rw [hval]; convert hb using 2; exact Fin.ext (Nat.mod_eq_of_lt b.2))
          rw [hval] at h1; convert h1 using 2
          exact Fin.ext (Nat.mod_mod_of_dvd (b.1 + 1) hd_dvd).symm
        · rw [hval] at hj ⊢; have h1 := h ⟨j.1 % d, Nat.mod_lt _ hd_pos⟩ hj
          convert h1 using 2
          exact Fin.ext (by dsimp; rw [Nat.mod_mod_of_dvd (j.1 + 1) hd_dvd, Nat.mod_add_mod])
      rw [noAdjWhiteWord_iff, noAdjWhiteWord_iff, hcnt, hadj]
      exact ⟨fun ⟨hc, ha⟩ ↦ ⟨⟨_, hc.symm⟩, Nat.eq_div_of_mul_eq_right hk_pos.ne' hc, ha⟩,
        fun ⟨hdvd, hc, ha⟩ ↦ ⟨by rw [hc, Nat.mul_div_cancel' hdvd], ha⟩⟩
    split_ifs with hdvd
    · refine Fintype.card_congr
        { toFun := fun ⟨⟨v, hv⟩, hr'⟩ ↦
            ⟨fixedByWordRotateEquiv Bool i ⟨v, hr'⟩, ((hpred _).mp (by simpa using hv)).2⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨⟨((fixedByWordRotateEquiv Bool i).symm w).1,
            (hpred w).mpr ⟨hdvd, hw⟩⟩, ((fixedByWordRotateEquiv Bool i).symm w).2⟩
          left_inv := fun ⟨⟨v, _⟩, hr'⟩ ↦ Subtype.ext <| Subtype.ext <| by
            dsimp only
            exact congrArg Subtype.val ((fixedByWordRotateEquiv Bool i).symm_apply_apply ⟨v, hr'⟩)
          right_inv := fun ⟨w, _⟩ ↦
            Subtype.ext ((fixedByWordRotateEquiv Bool i).apply_symm_apply w) }
    · have : IsEmpty {x : X // wordRotate r i x.1 = x.1} := ⟨fun ⟨⟨v, hv⟩, hr'⟩ ↦
        hdvd ((hpred (fixedByWordRotateEquiv Bool i ⟨v, hr'⟩)).mp (by simpa using hv)).1⟩
      exact Fintype.card_eq_zero
  have hsum_G : (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
      ∑ i ∈ Finset.Icc 1 r, Fintype.card {x : X // wordRotate r i x.1 = x.1} :=
    Finset.sum_bij' (fun (g : G) _ ↦ if g.toAdd.val = 0 then r else g.toAdd.val)
      (fun i _ ↦ Multiplicative.ofAdd (i : ZMod r))
      (fun g _ ↦ Finset.mem_Icc.mpr <| by
        split_ifs with h0
        · exact ⟨hr, le_rfl⟩
        · exact ⟨Nat.pos_of_ne_zero h0, (ZMod.val_lt _).le⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun g _ ↦ Multiplicative.toAdd.injective <| by
        split_ifs with h0
        · rw [toAdd_ofAdd, ZMod.natCast_self]
          exact ZMod.val_injective r (by rw [ZMod.val_zero, h0])
        · simp)
      (fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; by_cases hir : i = r; · subst hir; simp
        have hv : (i : ZMod r).val = i := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_ne hi.2 hir)]
        simp [hv, show i ≠ 0 by omega])
      (fun g _ ↦ Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
            have hr' : wordRotate r g.toAdd.val x.1 = x.1 := by
              have := congrArg Subtype.val hx; change g • x.1 = x.1 at this
              rwa [cyclicRotateMulAction_smul] at this
            split_ifs with h0 <;> [exact wordRotate_self r x.1; exact hr']⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext <| by
            change wordRotate r g.toAdd.val x.1 = x.1
            split_ifs at hx with h0 <;> [exact h0 ▸ wordRotate_zero r x.1; exact hx]⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
  have hgroup : (∑ i ∈ Finset.Icc 1 r, Fintype.card {x : X // wordRotate r i x.1 = x.1}) =
      ∑ k ∈ r.divisors, if k ∣ s then Nat.totient k * Fintype.card {w : Fin (r / k) → Bool //
        NoAdjWhiteWord (r / k) (s / k) w} else 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ hfixed i]
    have himg : (Finset.Icc 1 r).image (Nat.gcd r) = r.divisors := by
      simpa using Nat.image_Icc_gcd_eq_divisors (by omega : 0 < r) one_pos
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.gcd r) (t := r.divisors) fun i hi ↦ by
      rw [← himg]; exact Finset.mem_image_of_mem _ hi]
    exact Finset.sum_bij' (fun d _ ↦ r / d) (fun k _ ↦ r / k)
      (fun _ hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩)
      (fun _ hk ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), by omega⟩)
      (fun _ hd ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega))
      (fun _ hk ↦ Nat.div_div_self (Nat.dvd_of_mem_divisors hk) (by omega))
      (fun d hd ↦ by
        rw [Finset.sum_congr rfl fun _ hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
          Nat.card_filter_Icc_gcd_eq_totient (by omega) (Nat.dvd_of_mem_divisors hd),
          Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega), smul_eq_mul, mul_ite, mul_zero])
  have hcast : (Fintype.card (NoAdjWhiteNecklace r s) : ℂ) * (r : ℂ) =
      ∑ k ∈ r.divisors, if k ∣ s then (Nat.totient k : ℂ) *
        (Fintype.card {w : Fin (r / k) → Bool // NoAdjWhiteWord (r / k) (s / k) w} : ℂ) else 0 := by
    have hnat := hburn.symm.trans (hsum_G.trans hgroup); exact_mod_cast hnat
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (r : ℂ) ≠ 0)
  rw [hcast, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_dvd := Nat.dvd_of_mem_divisors hk; have hk_pos := Nat.pos_of_mem_divisors hk
  by_cases hks : k ∣ s
  · have hmul := card_noAdjWhiteWord_mul (Nat.div_pos (Nat.le_of_dvd (by omega) hk_dvd) hk_pos)
      (Nat.div_pos (Nat.le_of_dvd (by omega) hks) hk_pos)
    have h2 : 2 * (s / k) ≤ r / k ↔ 2 * s ≤ r := by
      have := Nat.mul_div_cancel' hk_dvd; have := Nat.mul_div_cancel' hks
      exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
    have hmC : ((s / k : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hks) hk_pos).ne'
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hr_eq : (r : ℂ) = (k : ℂ) * ((r / k : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hk_dvd).symm
    by_cases h2sr : 2 * s ≤ r
    · simp only [h2.mpr h2sr, ↓reduceIte] at hmul
      have hmul' : ((s / k : ℕ) : ℂ) * (Fintype.card {w : Fin (r / k) → Bool //
          NoAdjWhiteWord (r / k) (s / k) w} : ℂ) = ((r / k : ℕ) : ℂ) *
            (((r / k - s / k - 1).choose (s / k - 1) : ℕ) : ℂ) := by exact_mod_cast hmul
      have hcard := eq_div_of_mul_eq hmC (by rw [mul_comm, hmul'])
      simp only [hks, h2sr, and_self, ↓reduceIte]; rw [hcard, hr_eq]; field_simp [hkC, hmC]
    · simp only [mt h2.mp h2sr, ↓reduceIte] at hmul
      have hmul' : ((s / k : ℕ) : ℂ) * (Fintype.card {w : Fin (r / k) → Bool //
          NoAdjWhiteWord (r / k) (s / k) w} : ℂ) = 0 := by exact_mod_cast hmul
      simp only [hks, h2sr, and_false, ↓reduceIte, zero_mul]
      rw [(mul_eq_zero.mp hmul').resolve_left hmC, mul_zero]
  · simp [hks]

/-- Witness matching `fig:Necklace` (`NecklaceProcess.pdf`): `WBWBB` is unique (`r = 5, s = 2`). -/
theorem card_noAdjWhiteNecklace_five_two : Fintype.card (NoAdjWhiteNecklace 5 2) = 1 := by
  have h := card_noAdjWhiteNecklace_eq_sum (r := 5) (s := 2) (by omega) (by omega)
  rw [show (5 : ℕ).divisors = {1, 5} by decide] at h; norm_num [Nat.totient_one] at h
  exact_mod_cast h

/-- Concrete witness: unique no-adjacent-white necklace of length `4` with `2` white beads. -/
theorem card_noAdjWhiteNecklace_four_two : Fintype.card (NoAdjWhiteNecklace 4 2) = 1 := by
  have h := card_noAdjWhiteNecklace_eq_sum (r := 4) (s := 2) (by omega) (by omega)
  rw [show (4 : ℕ).divisors = {1, 2, 4} by decide] at h
  norm_num [Nat.totient_one, Nat.totient_two] at h; exact_mod_cast h

/-! ### Bivariate generating function, analyticity, and combinatorial transfer -/

/-- `k`-th necklace denominator `H_k(x, y) = 1 - x^k - y^k x^{2k}`. -/
def necklaceDenom (k : ℕ) (x y : ℂ) : ℂ := 1 - x ^ k - y ^ k * x ^ (2 * k)
theorem necklaceDenom_def :
    necklaceDenom = fun (k : ℕ) (x y : ℂ) ↦ 1 - x ^ k - y ^ k * x ^ (2 * k) := by rfl
@[simp] theorem necklaceDenom_apply (k : ℕ) (x y : ℂ) :
    necklaceDenom k x y = 1 - x ^ k - y ^ k * x ^ (2 * k) := by rfl

/-- `k`-th summand `(φ(k+1)/(k+1)) log((1 - x^{k+1}) / H_{k+1}(x, y))` of `N(x, y)`. -/
noncomputable def necklaceTerm (k : ℕ) (x y : ℂ) : ℂ :=
  ((Nat.totient (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
    Complex.log ((1 - x ^ (k + 1)) / necklaceDenom (k + 1) x y)
theorem necklaceTerm_def :
    necklaceTerm = fun (k : ℕ) (x y : ℂ) ↦ ((Nat.totient (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
      Complex.log ((1 - x ^ (k + 1)) / necklaceDenom (k + 1) x y) := by rfl
@[simp] theorem necklaceTerm_apply (k : ℕ) (x y : ℂ) :
    necklaceTerm k x y = ((Nat.totient (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
      Complex.log ((1 - x ^ (k + 1)) / necklaceDenom (k + 1) x y) := by rfl

/-- Full bivariate necklace generating function `N(x, y) = ∑_{k ≥ 1} (φ(k)/k) log((1-x^k)/H_k)`. -/
noncomputable def necklaceGF (x y : ℂ) : ℂ := ∑' k : ℕ, necklaceTerm k x y
theorem necklaceGF_def : necklaceGF = fun (x y : ℂ) ↦ ∑' k : ℕ, necklaceTerm k x y := by rfl
@[simp] theorem necklaceGF_apply (x y : ℂ) : necklaceGF x y = ∑' k : ℕ, necklaceTerm k x y := by rfl

/-- Higher-order (`k ≥ 2`) tail `∑_{k ≥ 2} (φ(k)/k) log((1 - x^k)/H_k(x, y))` of `N(x, y)`. -/
noncomputable def necklaceTail (x y : ℂ) : ℂ := ∑' k : ℕ, necklaceTerm (k + 1) x y
theorem necklaceTail_def :
    necklaceTail = fun (x y : ℂ) ↦ ∑' k : ℕ, necklaceTerm (k + 1) x y := by rfl
@[simp] theorem necklaceTail_apply (x y : ℂ) :
    necklaceTail x y = ∑' k : ℕ, necklaceTerm (k + 1) x y := by rfl

private theorem necklaceTerm_eq_neg_log {k : ℕ} {x y : ℂ} (hx : ‖x‖ < 1)
    (hw : ‖y ^ (k + 1) * x ^ (2 * (k + 1)) / (1 - x ^ (k + 1))‖ < 1) :
    necklaceTerm k x y = ((Nat.totient (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
      (-Complex.log (1 - y ^ (k + 1) * x ^ (2 * (k + 1)) / (1 - x ^ (k + 1)))) := by
  have h1x : 1 - x ^ (k + 1) ≠ 0 := fun h0 ↦
    (pow_lt_one₀ (norm_nonneg x) hx (Nat.succ_ne_zero k)).ne
      (by rw [← norm_pow, ← sub_eq_zero.mp h0, norm_one])
  set w := y ^ (k + 1) * x ^ (2 * (k + 1)) / (1 - x ^ (k + 1))
  have hre : 0 < (1 - w).re := by have := Complex.re_le_norm w; simp only [sub_re, one_re]; linarith
  have hne : 1 - w ≠ 0 := fun h ↦ by simp [h] at hre
  have hlt : (1 - w).arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) fun h ↦ by
    linarith [(Complex.arg_eq_pi_iff.mp h).1]
  rw [necklaceTerm_apply, show (1 - x ^ (k + 1)) / necklaceDenom (k + 1) x y = (1 - w)⁻¹ by
      dsimp [w]; rw [necklaceDenom_apply]; field_simp [h1x],
    ← show Complex.exp (-Complex.log (1 - w)) = (1 - w)⁻¹ by
      rw [Complex.exp_neg, Complex.exp_log hne], Complex.log_exp] <;>
    simp only [neg_im, Complex.log_im] <;> linarith [Complex.neg_pi_lt_arg (1 - w)]

private theorem analyticAt_necklaceTerm {m : ℕ} {x y : ℂ} (hx : ‖x‖ < 1)
    (hw : ‖y ^ (m + 1) * x ^ (2 * (m + 1)) / (1 - x ^ (m + 1))‖ < 1) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ necklaceTerm m z.1 z.2) (x, y) := by
  have h1x : 1 - x ^ (m + 1) ≠ 0 := fun h0 ↦
    (pow_lt_one₀ (norm_nonneg x) hx (Nat.succ_ne_zero m)).ne
      (by rw [← norm_pow, ← sub_eq_zero.mp h0, norm_one])
  have hwa : AnalyticAt ℂ (fun z : ℂ × ℂ ↦
      z.2 ^ (m + 1) * z.1 ^ (2 * (m + 1)) / (1 - z.1 ^ (m + 1))) (x, y) :=
    ((analyticAt_snd.pow _).fun_mul (analyticAt_fst.pow _)).div
      (analyticAt_const.fun_sub (analyticAt_fst.pow _)) h1x
  have hslit : 1 - y ^ (m + 1) * x ^ (2 * (m + 1)) / (1 - x ^ (m + 1)) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl <| by
      have := Complex.re_le_norm (y ^ (m + 1) * x ^ (2 * (m + 1)) / (1 - x ^ (m + 1)))
      simp only [sub_re, one_re]; linarith)
  have heq : (fun z : ℂ × ℂ ↦ necklaceTerm m z.1 z.2) =ᶠ[𝓝 (x, y)] fun z ↦
      ((Nat.totient (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
        (-Complex.log (1 - z.2 ^ (m + 1) * z.1 ^ (2 * (m + 1)) / (1 - z.1 ^ (m + 1)))) := by
    filter_upwards [(continuous_norm.comp continuous_fst).continuousAt.eventually (gt_mem_nhds hx),
      (continuous_norm.continuousAt.comp hwa.continuousAt).eventually (gt_mem_nhds hw)]
      with z hz1 hz2
    exact necklaceTerm_eq_neg_log hz1 hz2
  exact (analyticAt_const.fun_mul ((analyticAt_const.fun_sub hwa).clog hslit).neg).congr heq.symm

private theorem norm_necklaceTerm_shift_le {k₀ : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁_lt : r₁ < 1)
    (hr₂ : 0 ≤ r₂) (hcond : r₁ ^ (k₀ + 1) + r₂ ^ (k₀ + 1) * r₁ ^ (2 * (k₀ + 1)) < 1)
    (k : ℕ) {x y : ℂ} (hx : ‖x‖ ≤ r₁) (hy : ‖y‖ ≤ r₂) :
    let q := r₂ * r₁ ^ 2; let c := q ^ (k₀ + 1) / (1 - r₁ ^ (k₀ + 1))
    q < 1 ∧ c < 1 ∧
      ‖y ^ (k + k₀ + 1) * x ^ (2 * (k + k₀ + 1)) / (1 - x ^ (k + k₀ + 1))‖ ≤ c * q ^ k ∧
      ‖necklaceTerm (k + k₀) x y‖ ≤ (c / (1 - c)) * q ^ k := by
  intro q c; set n := k + k₀ + 1
  have h1r₁ : 0 < 1 - r₁ ^ (k₀ + 1) := sub_pos.mpr (pow_lt_one₀ hr₁ hr₁_lt (Nat.succ_ne_zero k₀))
  have hqp : ∀ m : ℕ, q ^ m = r₂ ^ m * r₁ ^ (2 * m) := fun m ↦ by
    dsimp [q]; rw [mul_pow, ← pow_mul, mul_comm 2]
  have hq_lt : q < 1 := by
    by_contra hq1; push Not at hq1
    linarith [one_le_pow₀ hq1 (n := k₀ + 1), hqp (k₀ + 1), pow_nonneg hr₁ (k₀ + 1)]
  have hc_lt : c < 1 := (div_lt_one h1r₁).mpr (by linarith [hqp (k₀ + 1)])
  have hw_le : ‖y ^ n * x ^ (2 * n) / (1 - x ^ n)‖ ≤ c * q ^ k := by
    have hden : 1 - r₁ ^ (k₀ + 1) ≤ ‖1 - x ^ n‖ := by
      have := norm_sub_norm_le (1 : ℂ) (x ^ n); rw [norm_one, norm_pow] at this
      linarith [(pow_le_pow_left₀ (norm_nonneg x) hx n).trans
        (pow_le_pow_of_le_one hr₁ hr₁_lt.le (by omega : k₀ + 1 ≤ n))]
    have hnum : ‖y ^ n * x ^ (2 * n)‖ ≤ q ^ n := by
      rw [norm_mul, norm_pow, norm_pow, hqp n]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) hy n)
        (pow_le_pow_left₀ (norm_nonneg x) hx (2 * n)) (by positivity) (by positivity)
    rw [norm_div]
    exact (div_le_div₀ (by positivity) hnum h1r₁ hden).trans_eq
      (by rw [show n = (k₀ + 1) + k by omega, pow_add, mul_div_right_comm])
  refine ⟨hq_lt, hc_lt, hw_le, ?_⟩
  have hq_nn : 0 ≤ q := mul_nonneg hr₂ (sq_nonneg r₁)
  have hc_nn : 0 ≤ c := div_nonneg (pow_nonneg hq_nn _) h1r₁.le
  set w := y ^ n * x ^ (2 * n) / (1 - x ^ n)
  have hw_lt : ‖w‖ < 1 :=
    (hw_le.trans (mul_le_of_le_one_right hc_nn (pow_le_one₀ hq_nn hq_lt.le))).trans_lt hc_lt
  have hlog_le : ‖-Complex.log (1 - w)‖ ≤ ‖w‖ / (1 - ‖w‖) := by
    have hgeom : HasSum (fun m : ℕ ↦ ‖w‖ ^ (m + 1)) (‖w‖ / (1 - ‖w‖)) := by
      simpa [pow_succ', div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one (norm_nonneg w) hw_lt).mul_left ‖w‖
    have hle : ∀ m : ℕ, ‖w ^ (m + 1) / ((m : ℂ) + 1)‖ ≤ ‖w‖ ^ (m + 1) := fun m ↦ by
      rw [norm_div, norm_pow, show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg w) _) (by exact_mod_cast Nat.succ_pos m)
    have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom.summable
    rw [← (Complex.hasSum_taylorSeries_neg_log' hw_lt).tsum_eq, ← hgeom.tsum_eq]
    exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hle hgeom.summable)
  rw [necklaceTerm_eq_neg_log (hx.trans_lt hr₁_lt) hw_lt, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_natCast]
  have htot : (Nat.totient n : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr (by exact_mod_cast Nat.totient_le n)
  exact (mul_le_mul htot hlog_le (norm_nonneg _) zero_le_one).trans <| by
    rw [one_mul, ← mul_div_right_comm]
    exact div_le_div₀ (by positivity) hw_le (sub_pos.mpr hc_lt)
      (by linarith [hw_le.trans (mul_le_of_le_one_right hc_nn (pow_le_one₀ hq_nn hq_lt.le))])

private theorem analyticOnNhd_necklaceTerm_shift (k₀ : ℕ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₁_lt : ρ₁ < 1) (hρ₂ : 0 < ρ₂)
    (hcond : ρ₁ ^ (k₀ + 1) + ρ₂ ^ (k₀ + 1) * ρ₁ ^ (2 * (k₀ + 1)) < 1) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ ∑' k : ℕ, necklaceTerm (k + k₀) z.1 z.2)
      (Metric.ball 0 ρ₁ ×ˢ Metric.ball 0 ρ₂) := by
  let S : Set (ℂ × ℂ) := Metric.ball 0 ρ₁ ×ˢ Metric.ball 0 ρ₂
  let q := ρ₂ * ρ₁ ^ 2; let c := q ^ (k₀ + 1) / (1 - ρ₁ ^ (k₀ + 1))
  obtain ⟨hq_lt, hc_lt, _, _⟩ := norm_necklaceTerm_shift_le hρ₁.le hρ₁_lt hρ₂.le hcond 0
    (x := 0) (y := 0) (by simp [hρ₁.le]) (by simp [hρ₂.le])
  have hq_nn : 0 ≤ q := mul_nonneg hρ₂.le (sq_nonneg ρ₁)
  have hc_nn : 0 ≤ c := div_nonneg (pow_nonneg hq_nn _)
    (sub_pos.mpr (pow_lt_one₀ hρ₁.le hρ₁_lt (Nat.succ_ne_zero k₀))).le
  have hM_sum : Summable (fun k : ℕ ↦ (c / (1 - c)) * q ^ k) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
  have hbound : ∀ k : ℕ, ∀ z ∈ S, ‖necklaceTerm (k + k₀) z.1 z.2‖ ≤ (c / (1 - c)) * q ^ k := by
    rintro k ⟨x, y⟩ ⟨hx, hy⟩; rw [Metric.mem_ball, dist_zero_right] at hx hy
    exact (norm_necklaceTerm_shift_le hρ₁.le hρ₁_lt hρ₂.le hcond k hx.le hy.le).2.2.2
  have hterm_an : ∀ k : ℕ, AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ necklaceTerm (k + k₀) z.1 z.2) S := by
    rintro k ⟨x, y⟩ ⟨hx, hy⟩; rw [Metric.mem_ball, dist_zero_right] at hx hy
    exact analyticAt_necklaceTerm (hx.trans hρ₁_lt)
      (((norm_necklaceTerm_shift_le hρ₁.le hρ₁_lt hρ₂.le hcond k hx.le hy.le).2.2.1.trans
        (mul_le_of_le_one_right hc_nn (pow_le_one₀ hq_nn hq_lt.le))).trans_lt hc_lt)
  let U : Set (Fin 2 → ℂ) := Set.univ.pi fun i : Fin 2 ↦ Metric.ball (0 : ℂ) (![ρ₁, ρ₂] i)
  have hU_mem : ∀ v ∈ U, (v 0, v 1) ∈ S := fun v hv ↦ ⟨hv 0 trivial, hv 1 trivial⟩
  have hF_an :
      AnalyticOnNhd ℂ (fun v : Fin 2 → ℂ ↦ ∑' k : ℕ, necklaceTerm (k + k₀) (v 0) (v 1)) U := by
    refine ContinuousOn.analyticOnNhd_of_differentiableAt_update
      ((continuousOn_tsum (fun k ↦ (hterm_an k).continuousOn) hM_sum hbound).comp
        (f := fun v : Fin 2 → ℂ ↦ (v 0, v 1)) (by fun_prop) hU_mem)
      (isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball) fun v hv i ↦ ?_
    have hvS := hU_mem v hv; fin_cases i <;> dsimp only
    · have hdx := Complex.differentiableOn_tsum_of_summable_norm hM_sum
        (fun k x hx ↦ ((hterm_an k (x, v 1) ⟨hx, hvS.2⟩).comp₂
          analyticAt_id analyticAt_const).differentiableAt.differentiableWithinAt)
        isOpen_ball fun k x hx ↦ hbound k (x, v 1) ⟨hx, hvS.2⟩
      convert (hdx (v 0) hvS.1).differentiableAt (isOpen_ball.mem_nhds hvS.1) using 1
      · funext x; simp
      · rfl
    · have hdy := Complex.differentiableOn_tsum_of_summable_norm hM_sum
        (fun k y hy ↦ ((hterm_an k (v 0, y) ⟨hvS.1, hy⟩).comp₂
          analyticAt_const analyticAt_id).differentiableAt.differentiableWithinAt)
        isOpen_ball fun k y hy ↦ hbound k (v 0, y) ⟨hvS.1, hy⟩
      convert (hdy (v 1) hvS.2).differentiableAt (isOpen_ball.mem_nhds hvS.2) using 1
      · funext y; simp
      · rfl
  let L : (ℂ × ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi fun i : Fin 2 ↦
    match i with | ⟨0, _⟩ => ContinuousLinearMap.fst ℂ ℂ ℂ | ⟨1, _⟩ => ContinuousLinearMap.snd ℂ ℂ ℂ
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hmem : L (x, y) ∈ U := fun i _ ↦ by fin_cases i <;> [simpa [L] using hx; simpa [L] using hy]
  exact ((hF_an (L (x, y)) hmem).comp (L.analyticAt (x, y))).congr
    (Filter.Eventually.of_forall fun z ↦ by simp [L])

/-- Joint analyticity of `necklaceGF` on `Metric.ball 0 (1 / 2) ×ˢ Metric.ball 0 1`. -/
theorem analyticOnNhd_necklaceGF :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ necklaceGF z.1 z.2)
      (Metric.ball 0 (1 / 2) ×ˢ Metric.ball 0 1) := by
  simpa [necklaceGF_def] using
    analyticOnNhd_necklaceTerm_shift 0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) one_pos
      (by norm_num)

/-- Joint analyticity of `necklaceTail` on `Metric.ball 0 ρ₁ ×ˢ Metric.ball 0 ρ₂` whenever
`0 < ρ₁ < 1`, `0 < ρ₂`, and `ρ₁ ^ 2 + ρ₂ ^ 2 * ρ₁ ^ 4 < 1`. -/
theorem analyticOnNhd_necklaceTail {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_lt : ρ₁ < 1)
    (hρ₂ : 0 < ρ₂) (hcond : ρ₁ ^ 2 + ρ₂ ^ 2 * ρ₁ ^ 4 < 1) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ necklaceTail z.1 z.2)
      (Metric.ball 0 ρ₁ ×ˢ Metric.ball 0 ρ₂) := by
  simpa [necklaceTail_def] using analyticOnNhd_necklaceTerm_shift 1 hρ₁ hρ₁_lt hρ₂ hcond

private theorem norm_bivarCoeff_le {f : ℂ → ℂ → ℂ} {r₁ r₂ R₁ R₂ M : ℝ}
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < R₁) (hr₂ : 0 < r₂) (hr₂_lt : r₂ < R₂)
    (hf : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ f z.1 z.2) (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂))
    (hM : ∀ x ∈ Metric.sphere (0 : ℂ) r₁, ∀ y ∈ Metric.sphere (0 : ℂ) r₂, ‖f x y‖ ≤ M) (r s : ℕ) :
    ‖bivarCoeff f r s‖ ≤ M * r₁ ^ (-(r : ℤ)) * r₂ ^ (-(s : ℤ)) := by
  rw [bivarCoeff_eq_bivarTorusIntegral hr₁ hr₁_lt hr₂ hr₂_lt hf r s, bivarTorusIntegral_apply]
  have hscale : (-1 / (4 * (Real.pi : ℂ) ^ 2)) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 2 := by
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2pi]; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  rw [show (-1 / (4 * (Real.pi : ℂ) ^ 2)) * (∯ z in T(0, ![r₁, r₂]),
      f (z 0) (z 1) * (z 0) ^ (-((r : ℤ) + 1)) * (z 1) ^ (-((s : ℤ) + 1))) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2 • ∯ z in T(0, ![r₁, r₂]),
        (∏ i : Fin 2, (z i - (0 : Fin 2 → ℂ) i) ^ (![r, s] i + 1))⁻¹ • f (z 0) (z 1) by
    rw [hscale, smul_eq_mul]; congr 2; funext z; rw [Fin.prod_univ_two, smul_eq_mul]
    simp only [Pi.zero_apply, sub_zero, mul_inv, ← zpow_natCast, ← zpow_neg]; push_cast; ring]
  refine (TauCeti.norm_torusIntegral_cauchyCoeff_le (f := fun z : Fin 2 → ℂ ↦ f (z 0) (z 1))
    (c := 0) (R := ![r₁, r₂]) (M := M) (fun i ↦ by fin_cases i <;> [exact hr₁; exact hr₂])
    (fun z hz ↦ hM (z 0) (by simpa using hz 0 trivial) (z 1) (by simpa using hz 1 trivial))
    ![r, s]).trans_eq ?_
  rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg,
    zpow_natCast, inv_pow]; ring

private theorem torusIntegrable_bivar {f : ℂ → ℂ → ℂ} {r₁ r₂ R₁ R₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < R₁) (hr₂ : 0 < r₂) (hr₂_lt : r₂ < R₂)
    (hf : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ f z.1 z.2) (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂))
    (r s : ℕ) :
    TorusIntegrable (fun z : Fin 2 → ℂ ↦
      f (z 0) (z 1) * (z 0) ^ (-((r : ℤ) + 1)) * (z 1) ^ (-((s : ℤ) + 1))) 0 ![r₁, r₂] := by
  have ht := TauCeti.continuous_torusMap (0 : Fin 2 → ℂ) ![r₁, r₂]
  have hf_cont : Continuous (fun θ : Fin 2 → ℝ ↦
      f (torusMap 0 ![r₁, r₂] θ 0) (torusMap 0 ![r₁, r₂] θ 1)) :=
    continuous_iff_continuousAt.mpr fun θ ↦ by
      have hsp := TauCeti.torusMap_mem_pi_sphere (c := (0 : Fin 2 → ℂ)) (R := ![r₁, r₂])
        (fun i ↦ by fin_cases i <;> [exact hr₁.le; exact hr₂.le]) θ
      have hm1 : torusMap 0 ![r₁, r₂] θ 0 ∈ ball (0 : ℂ) R₁ := by
        rw [mem_ball, dist_zero_right, show ‖torusMap 0 ![r₁, r₂] θ 0‖ = r₁ by
          simpa using hsp 0 trivial]; exact hr₁_lt
      have hm2 : torusMap 0 ![r₁, r₂] θ 1 ∈ ball (0 : ℂ) R₂ := by
        rw [mem_ball, dist_zero_right, show ‖torusMap 0 ![r₁, r₂] θ 1‖ = r₂ by
          simpa using hsp 1 trivial]; exact hr₂_lt
      exact (hf _ ⟨hm1, hm2⟩).continuousAt.comp_of_eq
        ((((continuous_apply 0).comp ht).prodMk ((continuous_apply 1).comp ht)).continuousAt) rfl
  have hne : ∀ (i : Fin 2), 0 < ![r₁, r₂] i → ∀ θ, torusMap 0 ![r₁, r₂] θ i ≠ 0 := fun i hi θ ↦ by
    have h := TauCeti.norm_torusMap_apply_sub_center (c := (0 : Fin 2 → ℂ)) (R := ![r₁, r₂])
      θ i hi.le
    rw [Pi.zero_apply, sub_zero] at h; exact norm_ne_zero_iff.mp (h ▸ hi.ne')
  exact ((hf_cont.mul (((continuous_apply 0).comp ht).zpow₀ _ fun θ ↦ Or.inl (hne 0 hr₁ θ))).mul
    (((continuous_apply 1).comp ht).zpow₀ _ fun θ ↦ Or.inl (hne 1 hr₂ θ))).integrableOn_Icc

private theorem iteratedDeriv_eq_zero_of_norm_le {f : ℂ → ℂ} {R C : ℝ} {n : ℕ} (hR : 0 < R)
    (hC0 : 0 ≤ C) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hC : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ C * ‖z‖ ^ (n + 1)) : iteratedDeriv n f 0 = 0 := by
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg _))
  let ε : ℝ := min (R / 2) (δ / ((n.factorial : ℝ) * C + 1))
  have hε : 0 < ε := lt_min (half_pos hR) (div_pos hδ (by positivity))
  have hεR : ε < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hle := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hε
    ⟨hf.mono (ball_subset_ball hεR.le),
      (hf.mono (closedBall_subset_ball hεR)).continuousOn.mono closure_ball_subset_closedBall⟩
    (C := C * ε ^ (n + 1)) fun z hz ↦ by
      rw [mem_sphere, dist_zero_right] at hz
      simpa [hz] using hC z (by rw [mem_ball, dist_zero_right, hz]; exact hεR)
  have hfac : (n.factorial : ℝ) * (C * ε ^ (n + 1)) / ε ^ n = (n.factorial : ℝ) * C * ε := by
    rw [pow_succ]; field_simp [pow_ne_zero n hε.ne']
  rw [hfac] at hle; rw [zero_add]
  have h1 : ((n.factorial : ℝ) * C + 1) * ε ≤ δ :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  nlinarith

/-- **Combinatorial coefficient identity**: for all `r ≥ 1` and `s ≥ 1`,
the number of no-adjacent-white necklaces with `r` beads and `s` white beads equals
`[x^r y^s] N(x, y)`. -/
theorem card_noAdjWhiteNecklace_eq_bivarCoeff {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (Fintype.card (NoAdjWhiteNecklace r s) : ℂ) = bivarCoeff necklaceGF r s := by
  have hpow1 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ {m : ℕ}, 1 ≤ m → t ^ m ≤ t :=
    fun {t} ht0 ht1 {m} hm ↦ by simpa [pow_one] using pow_le_pow_of_le_one ht0 ht1 hm
  have hdpow : ∀ (w : ℂ) (m N : ℕ), iteratedDeriv N (fun z : ℂ ↦ w * z ^ m) 0 =
      if m = N then w * (N.factorial : ℂ) else 0 := fun w m N ↦ by
    rw [iteratedDeriv_const_mul _ ((analyticAt_id.pow m).contDiffAt.of_le le_top),
      iteratedDeriv_pow]
    split_ifs with h
    · subst h; simp [Nat.descFactorial_self]
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · simp [zero_pow (by omega : m - N ≠ 0)]
  have h1x_ne : ∀ (n : ℕ), 1 ≤ n → ∀ x ∈ Metric.ball (0 : ℂ) (1 / 4), 1 - x ^ n ≠ 0 :=
    fun n hn x hx h0 ↦ by
      rw [mem_ball, dist_zero_right] at hx
      exact (pow_lt_one₀ (norm_nonneg x) (by linarith) (by omega : n ≠ 0)).ne
        (by rw [← norm_pow, ← sub_eq_zero.mp h0, norm_one])
  have hcd_fin : ∀ {R : ℝ} {f p : ℂ → ℂ} {N : ℕ}, 0 < R →
      DifferentiableOn ℂ f (ball 0 R) → DifferentiableOn ℂ p (ball 0 R) →
      (∃ C ≥ 0, ∀ z ∈ ball (0 : ℂ) R, ‖f z - p z‖ ≤ C * ‖z‖ ^ (N + 1)) →
      iteratedDeriv N f 0 = iteratedDeriv N p 0 := fun {R f p N} hR hf hp ⟨C, hC0, hC⟩ ↦ by
    have h0 := iteratedDeriv_eq_zero_of_norm_le hR hC0 (hf.sub hp) hC
    have hcd : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g (ball 0 R) → ContDiffAt ℂ N g 0 := fun hg ↦
      (hg.analyticOnNhd isOpen_ball 0 (mem_ball_self hR)).contDiffAt.of_le le_top
    rw [show (f - p) = fun z ↦ f z - p z from rfl, iteratedDeriv_fun_sub (hcd hf) (hcd hp),
      sub_eq_zero] at h0; exact h0
  let g : ℂ → ℂ := fun x ↦ ∑ k ∈ s.divisors,
    ((Nat.totient k : ℂ) / (k : ℂ)) * ((s.factorial : ℂ) / ((s / k : ℕ) : ℂ)) *
      (x ^ (2 * s) / (1 - x ^ k) ^ (s / k))
  have hy_eq : ∀ x ∈ Metric.ball (0 : ℂ) (1 / 4),
      iteratedDeriv s (fun y ↦ necklaceGF x y) 0 = g x := fun x hx ↦ by
    have hx_lt : ‖x‖ < 1 / 4 := by rwa [mem_ball, dist_zero_right] at hx
    have hgf_d : DifferentiableOn ℂ (fun y ↦ necklaceGF x y) (ball 0 (1 / 2)) := fun y hy ↦
      ((analyticOnNhd_necklaceGF (x, y) ⟨by rw [mem_ball, dist_zero_right]; linarith,
        by rw [mem_ball, dist_zero_right] at hy ⊢; linarith⟩).comp₂
        analyticAt_const analyticAt_id).differentiableAt.differentiableWithinAt
    have hterm_d : ∀ k : ℕ, DifferentiableOn ℂ (fun y ↦ necklaceTerm k x y) (ball 0 (1 / 2)) :=
      fun k y hy ↦ by
        have hnb := norm_necklaceTerm_shift_le (k₀ := 0) (r₁ := 1 / 4) (r₂ := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) k hx_lt.le
          (mem_ball_zero_iff.mp hy).le
        exact ((analyticAt_necklaceTerm (by linarith)
          ((hnb.2.2.1.trans (mul_le_of_le_one_right (by norm_num)
            (pow_le_one₀ (by norm_num) (by norm_num)))).trans_lt (by norm_num))).comp₂
          analyticAt_const analyticAt_id).differentiableAt.differentiableWithinAt
    have hgf_fin : iteratedDeriv s (fun y ↦ necklaceGF x y) 0 =
        ∑ k ∈ Finset.range s, iteratedDeriv s (fun y ↦ necklaceTerm k x y) 0 := by
      rw [hcd_fin (by norm_num : (0 : ℝ) < 1 / 2) hgf_d
        (DifferentiableOn.fun_sum fun k _ ↦ hterm_d k) ⟨4, by norm_num, fun y hy ↦ ?_⟩,
        iteratedDeriv_fun_sum fun k _ ↦ ((hterm_d k).analyticOnNhd isOpen_ball 0
          (mem_ball_self (by norm_num))).contDiffAt.of_le le_top]
      rw [mem_ball, dist_zero_right] at hy
      have hnb := fun k ↦ norm_necklaceTerm_shift_le (k₀ := s) (r₁ := 1 / 4) (r₂ := ‖y‖)
        (by norm_num) (by norm_num) (norm_nonneg y) (by
          have h1 : (1 / 4 : ℝ) ^ (s + 1) ≤ 1 / 4 := hpow1 (by norm_num) (by norm_num) (by omega)
          have h2 : ‖y‖ ^ (s + 1) ≤ 1 := pow_le_one₀ (norm_nonneg y) (by linarith)
          have h3 : (1 / 4 : ℝ) ^ (2 * (s + 1)) ≤ 1 / 4 :=
            hpow1 (by norm_num) (by norm_num) (by omega)
          nlinarith [pow_nonneg (norm_nonneg y) (s + 1)]) k hx_lt.le le_rfl
      have hsum0 : Summable (fun k : ℕ ↦ necklaceTerm k x y) := Summable.of_norm <|
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
          simpa using (norm_necklaceTerm_shift_le (k₀ := 0) (r₁ := 1 / 4) (r₂ := 1 / 2)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) k hx_lt.le hy.le).2.2.2)
          ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2 * (1 / 4) ^ 2)
            (by norm_num)).mul_left _)
      rw [show necklaceGF x y - ∑ k ∈ Finset.range s, necklaceTerm k x y =
          ∑' k : ℕ, necklaceTerm (k + s) x y by
        rw [necklaceGF_apply, ← hsum0.sum_add_tsum_nat_add s, add_sub_cancel_left]]
      have hq : ‖y‖ * (1 / 4 : ℝ) ^ 2 ≤ 1 / 2 := by nlinarith [norm_nonneg y]
      have hc : (‖y‖ * (1 / 4 : ℝ) ^ 2) ^ (s + 1) / (1 - (1 / 4 : ℝ) ^ (s + 1)) ≤
          ‖y‖ ^ (s + 1) / 12 := by
        have h1 : (3 / 4 : ℝ) ≤ 1 - (1 / 4 : ℝ) ^ (s + 1) := by
          linarith [hpow1 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by omega : 1 ≤ s + 1)]
        have h2 : ((1 / 4 : ℝ) ^ 2) ^ (s + 1) ≤ 1 / 16 :=
          (hpow1 (by norm_num : (0 : ℝ) ≤ (1 / 4) ^ 2) (by norm_num)
            (by omega : 1 ≤ s + 1)).trans_eq (by norm_num)
        rw [mul_pow]
        exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity))
          (by norm_num) h1).trans_eq (by ring)
      have hc2 : (‖y‖ * (1 / 4 : ℝ) ^ 2) ^ (s + 1) / (1 - (1 / 4 : ℝ) ^ (s + 1)) ≤ 1 / 2 := by
        have : ‖y‖ ^ (s + 1) ≤ 1 := pow_le_one₀ (norm_nonneg y) (by linarith); linarith
      have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hle : ∀ k : ℕ, ‖necklaceTerm (k + s) x y‖ ≤ (2 * ‖y‖ ^ (s + 1)) * (1 / 2 : ℝ) ^ k :=
        fun k ↦ (hnb k).2.2.2.trans <| mul_le_mul
          ((div_le_div₀ (by positivity) hc (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans
            (by linarith [pow_nonneg (norm_nonneg y) (s + 1)]))
          (pow_le_pow_left₀ (by positivity) hq k) (by positivity) (by positivity)
      have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hgeom.summable.mul_left _)
      exact (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hle
        (hgeom.summable.mul_left _)).trans_eq (by
          rw [tsum_mul_left, hgeom.tsum_eq]; ring))
    have hterm_s : ∀ k : ℕ, iteratedDeriv s (fun y ↦ necklaceTerm k x y) 0 =
        if k + 1 ∣ s then ((Nat.totient (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
          ((s.factorial : ℂ) / ((s / (k + 1) : ℕ) : ℂ)) *
          (x ^ (2 * s) / (1 - x ^ (k + 1)) ^ (s / (k + 1))) else 0 := fun k ↦ by
      set n := k + 1; set u_x := x ^ (2 * n) / (1 - x ^ n)
      have hux : ‖u_x‖ ≤ 1 / 12 := by
        have h1 : (3 / 4 : ℝ) ≤ ‖1 - x ^ n‖ := by
          have := norm_sub_norm_le (1 : ℂ) (x ^ n); rw [norm_one, norm_pow] at this
          linarith [(hpow1 (norm_nonneg x) (by linarith) (by omega : 1 ≤ n)).trans hx_lt.le]
        have h3 : ‖x‖ ^ (2 * n) ≤ 1 / 16 := by
          rw [pow_mul]; exact (hpow1 (by positivity) (by nlinarith [norm_nonneg x])
            (by omega)).trans (by nlinarith [norm_nonneg x])
        dsimp [u_x]; rw [norm_div, norm_pow]
        exact (div_le_div₀ (by positivity) h3 (by norm_num) h1).trans_eq (by norm_num)
      let p_y : ℂ → ℂ := fun y ↦ ∑ m ∈ Finset.range s,
        (((Nat.totient n : ℂ) / (n : ℂ)) * (1 / ((m + 1 : ℕ) : ℂ)) * u_x ^ (m + 1)) *
          y ^ (n * (m + 1))
      rw [hcd_fin (by norm_num : (0 : ℝ) < 1 / 2) (hterm_d k)
        (fun y _ ↦ (by fun_prop : DifferentiableAt ℂ p_y y).differentiableWithinAt)
        ⟨2, by norm_num, fun y hy ↦ ?_⟩]
      · dsimp only [p_y]
        rw [iteratedDeriv_fun_sum fun m _ ↦
          (by fun_prop : AnalyticAt ℂ (fun y : ℂ ↦ _ * y ^ _) 0).contDiffAt.of_le le_top]
        simp_rw [hdpow]; split_ifs with hdvd
        · have hm_pos : 1 ≤ s / n := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.succ_pos k)
          rw [Finset.sum_eq_single (s / n - 1)]
          · rw [Nat.sub_add_cancel hm_pos, Nat.mul_div_cancel' hdvd,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; dsimp [u_x]
            rw [div_pow, ← pow_mul, mul_assoc 2, Nat.mul_div_cancel' hdvd]; ring
          · intro m _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (by
              have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
                (h.trans (Nat.mul_div_cancel' hdvd).symm); omega) hne
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]
            have := Nat.div_le_self s n; omega
        · exact Finset.sum_eq_zero fun m _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨m + 1, h.symm⟩ hdvd
      · rw [mem_ball, dist_zero_right] at hy; set w := u_x * y ^ n
        have hwy : ‖w‖ ≤ ‖y‖ := by
          dsimp [w]; rw [norm_mul, norm_pow]
          have : ‖y‖ ^ n ≤ ‖y‖ := hpow1 (norm_nonneg y) (by linarith) (by omega)
          nlinarith [norm_nonneg u_x, norm_nonneg y]
        have hw : ‖y ^ n * x ^ (2 * n) / (1 - x ^ n)‖ < 1 := by
          rw [show y ^ n * x ^ (2 * n) / (1 - x ^ n) = w by dsimp [w, u_x]; ring]; linarith
        have hsum_log := (Complex.hasSum_taylorSeries_neg_log' hw).mul_left
          ((Nat.totient n : ℂ) / (n : ℂ))
        have hrew : necklaceTerm k x y - p_y y = ∑' m : ℕ,
            ((Nat.totient n : ℂ) / (n : ℂ)) * (w ^ (m + s + 1) / ((m + s : ℂ) + 1)) := by
          rw [necklaceTerm_eq_neg_log (by linarith) hw, ← hsum_log.tsum_eq,
            ← hsum_log.summable.sum_add_tsum_nat_add s]
          have hfin : (∑ m ∈ Finset.range s, ((Nat.totient n : ℂ) / (n : ℂ)) *
              ((y ^ n * x ^ (2 * n) / (1 - x ^ n)) ^ (m + 1) / ((m : ℂ) + 1))) = p_y y :=
            Finset.sum_congr rfl fun m _ ↦ by
              rw [show y ^ n * x ^ (2 * n) / (1 - x ^ n) = u_x * y ^ n by dsimp [u_x]; ring,
                mul_pow, ← pow_mul]; push_cast; ring
          rw [hfin, add_sub_cancel_left]; congr 1; funext m
          rw [show y ^ n * x ^ (2 * n) / (1 - x ^ n) = w by dsimp [w, u_x]; ring]
          push_cast; ring_nf
        rw [hrew]
        have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have htot : (Nat.totient n : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr (Nat.succ_pos k))).mpr (by exact_mod_cast Nat.totient_le n)
        have hle : ∀ m : ℕ, ‖((Nat.totient n : ℂ) / (n : ℂ)) *
            (w ^ (m + s + 1) / ((m + s : ℂ) + 1))‖ ≤ ‖y‖ ^ (s + 1) * (1 / 2 : ℝ) ^ m := fun m ↦ by
          rw [norm_mul, norm_div, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
            show ((m + s : ℂ) + 1) = ((m + s + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
          have h1 : ‖w‖ ^ (m + s + 1) / ((m + s + 1 : ℕ) : ℝ) ≤ ‖y‖ ^ (s + 1) * (1 / 2 : ℝ) ^ m :=
            (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos _)).trans <| by
              rw [show m + s + 1 = (s + 1) + m by omega, pow_add]
              exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwy _)
                (pow_le_pow_left₀ (norm_nonneg w) (by linarith) m) (by positivity) (by positivity)
          exact (mul_le_mul htot h1 (by positivity) zero_le_one).trans (by rw [one_mul])
        have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
          (hgeom.summable.mul_left _)
        exact (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hle
          (hgeom.summable.mul_left _)).trans_eq (by rw [tsum_mul_left, hgeom.tsum_eq]; ring))
    rw [hgf_fin]; simp_rw [hterm_s]; dsimp [g]
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k + 1) (fun k _ hne ↦ by
      by_contra hnot; apply hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Nat.mem_divisors.mpr ⟨h, by omega⟩) hnot])
      (fun _ _ _ _ _ _ h ↦ by omega) (fun d hd hne ↦ ?_) (fun k _ hne ↦ by
        by_cases h : k + 1 ∣ s <;> [simp [h]; exact absurd (by simp [h]) hne])
    have hd_pos := Nat.pos_of_mem_divisors hd; have hd_dvd := Nat.dvd_of_mem_divisors hd
    exact ⟨d - 1, Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) hd_dvd; omega),
      fun h0 ↦ hne (by simpa [Nat.sub_add_cancel hd_pos, hd_dvd] using h0),
      Nat.sub_add_cancel hd_pos⟩
  have hterm_x : ∀ k ∈ s.divisors, iteratedDeriv r
      (fun x : ℂ ↦ ((Nat.totient k : ℂ) / (k : ℂ)) * ((s.factorial : ℂ) / ((s / k : ℕ) : ℂ)) *
        (x ^ (2 * s) / (1 - x ^ k) ^ (s / k))) 0 =
      if k ∣ r ∧ 2 * s ≤ r then ((Nat.totient k : ℂ) / (k : ℂ)) *
        (((r / k - s / k - 1).choose (s / k - 1) : ℂ) / ((s / k : ℕ) : ℂ)) *
        ((r.factorial : ℂ) * (s.factorial : ℂ)) else 0 := fun k hk ↦ by
    have hk_pos := Nat.pos_of_mem_divisors hk; have hk_dvd := Nat.dvd_of_mem_divisors hk
    have hm_pos : 1 ≤ s / k := Nat.div_pos (Nat.le_of_dvd (by omega) hk_dvd) hk_pos
    set m := s / k - 1; have hm1 : m + 1 = s / k := Nat.sub_add_cancel hm_pos
    set a := ((Nat.totient k : ℂ) / (k : ℂ)) * ((s.factorial : ℂ) / ((s / k : ℕ) : ℂ))
    let p_x : ℂ → ℂ := fun x ↦ ∑ j ∈ Finset.range (r + 1),
      (a * (((j + m).choose m : ℕ) : ℂ)) * x ^ (2 * s + k * j)
    have hsum_r : Summable (fun j : ℕ ↦ ((j + r + 1 + m).choose m : ℝ) * (1 / 4 : ℝ) ^ j) := by
      have hs0 := ((hasSum_choose_mul_geometric_of_norm_lt_one m (r := (1 / 4 : ℝ))
        (by norm_num)).summable.comp_injective (fun a b (h : a + (r + 1) = b + (r + 1)) ↦
          by omega)).mul_right ((4 : ℝ) ^ (r + 1))
      refine hs0.congr fun j ↦ ?_; dsimp only [Function.comp_apply]
      rw [show j + (r + 1) + m = j + r + 1 + m by omega, pow_add, mul_assoc, mul_assoc,
        ← mul_pow]; norm_num
    rw [hcd_fin (by norm_num : (0 : ℝ) < 1 / 4)
      (fun x hx ↦ (by fun_prop (disch := exact pow_ne_zero _ (h1x_ne k hk_pos x hx)) :
        DifferentiableAt ℂ _ x).differentiableWithinAt)
      (fun x _ ↦ (by fun_prop : DifferentiableAt ℂ p_x x).differentiableWithinAt)
      ⟨‖a‖ * ∑' j, ((j + r + 1 + m).choose m : ℝ) * (1 / 4 : ℝ) ^ j,
        mul_nonneg (norm_nonneg a) (tsum_nonneg fun _ ↦ by positivity), fun x hx ↦ ?_⟩]
    · dsimp only [p_x]
      rw [iteratedDeriv_fun_sum fun j _ ↦
        (by fun_prop : AnalyticAt ℂ (fun x : ℂ ↦ _ * x ^ _) 0).contDiffAt.of_le le_top]
      simp_rw [hdpow]; split_ifs with hcond
      · rcases hcond with ⟨hkr, h2sr⟩
        have h2div : 2 * (s / k) ≤ r / k := by
          have := Nat.mul_div_cancel' hkr; have := Nat.mul_div_cancel' hk_dvd; nlinarith
        rw [Finset.sum_eq_single (r / k - 2 * (s / k))]
        · have heq : 2 * s + k * (r / k - 2 * (s / k)) = r := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hkr, ← mul_assoc, mul_comm k 2,
              mul_assoc, Nat.mul_div_cancel' hk_dvd]; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h,
            show r / k - 2 * (s / k) + m = r / k - s / k - 1 by omega]; dsimp [a, m]; ring
        · intro j _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (by
            have := Nat.mul_div_cancel' hkr; have := Nat.mul_div_cancel' hk_dvd
            have := Nat.eq_of_mul_eq_mul_left hk_pos
              (show k * (2 * (s / k) + j) = k * (r / k) by linarith); omega) hne
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]
          have := Nat.div_le_self r k; omega
      · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd
          ⟨by rcases hk_dvd with ⟨t, rfl⟩; exact ⟨2 * t + j, by linarith⟩, by omega⟩ hcond
    · rw [mem_ball, dist_zero_right] at hx
      have hxk : ‖x ^ k‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) (by linarith) hk_pos.ne'
      have hhs := (hasSum_choose_mul_geometric_of_norm_lt_one m hxk).mul_left (a * x ^ (2 * s))
      rw [show a * (x ^ (2 * s) / (1 - x ^ k) ^ (s / k)) - p_x x =
          ∑' j : ℕ, (a * (((j + r + 1 + m).choose m : ℕ) : ℂ)) *
            x ^ (2 * s + k * (j + (r + 1))) by
        rw [show a * (x ^ (2 * s) / (1 - x ^ k) ^ (s / k)) =
          a * x ^ (2 * s) * (1 / (1 - x ^ k) ^ (m + 1)) by rw [hm1]; ring,
          ← hhs.tsum_eq, ← hhs.summable.sum_add_tsum_nat_add (r + 1)]
        have hfin : (∑ j ∈ Finset.range (r + 1),
            a * x ^ (2 * s) * ((((j + m).choose m : ℕ) : ℂ) * (x ^ k) ^ j)) = p_x x :=
          Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, ← pow_mul]; ring
        rw [hfin, add_sub_cancel_left]; congr 1; funext j
        rw [show j + (r + 1) + m = j + r + 1 + m by omega, pow_add, ← pow_mul]; ring]
      have hle : ∀ j : ℕ, ‖(a * (((j + r + 1 + m).choose m : ℕ) : ℂ)) *
          x ^ (2 * s + k * (j + (r + 1)))‖ ≤
          (‖a‖ * ‖x‖ ^ (r + 1)) * (((j + r + 1 + m).choose m : ℝ) * (1 / 4 : ℝ) ^ j) := fun j ↦ by
        simp only [norm_mul, norm_pow, Complex.norm_natCast]
        have hx1 : ‖x‖ ^ (2 * s + k * (j + (r + 1))) ≤ ‖x‖ ^ (r + 1) * (1 / 4 : ℝ) ^ j := by
          rw [pow_add, mul_add, pow_add]
          have h1 : ‖x‖ ^ (2 * s) ≤ 1 := pow_le_one₀ (norm_nonneg x) (by linarith)
          have h2 : ‖x‖ ^ (k * j) ≤ (1 / 4 : ℝ) ^ j := by
            rw [pow_mul]; exact pow_le_pow_left₀ (by positivity)
              ((hpow1 (norm_nonneg x) (by linarith) hk_pos).trans hx.le) j
          have h3 : ‖x‖ ^ (k * (r + 1)) ≤ ‖x‖ ^ (r + 1) :=
            pow_le_pow_of_le_one (norm_nonneg x) (by linarith) (Nat.le_mul_of_pos_left _ hk_pos)
          exact (mul_le_of_le_one_left (by positivity) h1).trans
            ((mul_le_mul h2 h3 (by positivity) (by positivity)).trans_eq (mul_comm _ _))
        calc ‖a‖ * ↑((j + r + 1 + m).choose m) * ‖x‖ ^ (2 * s + k * (j + (r + 1)))
            ≤ ‖a‖ * ↑((j + r + 1 + m).choose m) * (‖x‖ ^ (r + 1) * (1 / 4 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left hx1 (by positivity)
          _ = _ := by ring
      have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hsum_r.mul_left _)
      exact (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hle (hsum_r.mul_left _)).trans_eq
        (by rw [tsum_mul_left]; ring))
  have hr_eq : iteratedDeriv r (fun x ↦ iteratedDeriv s (fun y ↦ necklaceGF x y) 0) 0 =
      iteratedDeriv r g 0 := Filter.EventuallyEq.iteratedDeriv_eq r <| by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with x hx
    exact hy_eq x hx
  have hg_d : ∀ k ∈ s.divisors, DifferentiableOn ℂ (fun x : ℂ ↦ ((Nat.totient k : ℂ) / (k : ℂ)) *
      ((s.factorial : ℂ) / ((s / k : ℕ) : ℂ)) * (x ^ (2 * s) / (1 - x ^ k) ^ (s / k)))
      (ball 0 (1 / 4)) := fun k hk x hx ↦
    (by fun_prop (disch := exact pow_ne_zero _ (h1x_ne k (Nat.pos_of_mem_divisors hk) x hx)) :
      DifferentiableAt ℂ _ x).differentiableWithinAt
  rw [bivarCoeff_apply, hr_eq, iteratedDeriv_fun_sum fun k hk ↦
    ((hg_d k hk).analyticOnNhd isOpen_ball 0 (mem_ball_self (by norm_num))).contDiffAt.of_le le_top,
    Finset.sum_congr rfl hterm_x, Finset.sum_div, card_noAdjWhiteNecklace_eq_sum hr hs]
  have hfac : (r.factorial : ℂ) * (s.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))
  have hdiv : (∑ k ∈ s.divisors, (if k ∣ r ∧ 2 * s ≤ r then ((Nat.totient k : ℂ) / (k : ℂ)) *
      (((r / k - s / k - 1).choose (s / k - 1) : ℂ) / ((s / k : ℕ) : ℂ)) *
      ((r.factorial : ℂ) * (s.factorial : ℂ)) else 0) / ((r.factorial : ℂ) * (s.factorial : ℂ))) =
      ∑ k ∈ s.divisors, if k ∣ r ∧ 2 * s ≤ r then ((Nat.totient k : ℂ) / (k : ℂ)) *
        (((r / k - s / k - 1).choose (s / k - 1) : ℂ) / ((s / k : ℕ) : ℂ)) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [hfac]
  rw [hdiv]
  have hsub : ∀ {A B : Finset ℕ} {P : ℕ → Prop} [DecidablePred P] (f : ℕ → ℂ),
      (∀ k ∈ A, P k → k ∈ B) → (∀ k ∈ B, k ∈ A → P k) →
      (∑ k ∈ A, if P k ∧ 2 * s ≤ r then f k else 0) =
        ∑ k ∈ A ∩ B, if 2 * s ≤ r then f k else 0 := fun {A B P _} f h1 h2 ↦ by
    rw [← Finset.sum_subset Finset.inter_subset_left fun k hk hnot ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_inter.mpr ⟨hk, h1 k hk h.1⟩) hnot]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [h2 k (Finset.mem_inter.mp hk).2 (Finset.mem_inter.mp hk).1]
  rw [hsub (A := r.divisors) (B := s.divisors) _ (fun k _ h ↦ Nat.mem_divisors.mpr ⟨h, by omega⟩)
      (fun k hk _ ↦ Nat.dvd_of_mem_divisors hk),
    hsub (A := s.divisors) (B := r.divisors) _ (fun k _ h ↦ Nat.mem_divisors.mpr ⟨h, by omega⟩)
      (fun k hk _ ↦ Nat.dvd_of_mem_divisors hk), Finset.inter_comm]

/-! ### Critical point, `SmoothMinimalCritical`, constants, and exponential tail bound -/

/-- Critical `x`-coordinate `p₁(ℓ) = (ℓ - 2) / (ℓ - 1)` for `H₁(x, y) = 1 - x - y x²`. -/
noncomputable def necklaceCritP (ℓ : ℝ) : ℝ := (ℓ - 2) / (ℓ - 1)
theorem necklaceCritP_def : necklaceCritP = fun ℓ : ℝ ↦ (ℓ - 2) / (ℓ - 1) := by rfl
@[simp] theorem necklaceCritP_apply (ℓ : ℝ) : necklaceCritP ℓ = (ℓ - 2) / (ℓ - 1) := by rfl

/-- Critical `y`-coordinate `q₁(ℓ) = (ℓ - 1) / (ℓ - 2)²` for `H₁(x, y) = 1 - x - y x²`. -/
noncomputable def necklaceCritQ (ℓ : ℝ) : ℝ := (ℓ - 1) / (ℓ - 2) ^ 2
theorem necklaceCritQ_def : necklaceCritQ = fun ℓ : ℝ ↦ (ℓ - 1) / (ℓ - 2) ^ 2 := by rfl
@[simp] theorem necklaceCritQ_apply (ℓ : ℝ) : necklaceCritQ ℓ = (ℓ - 1) / (ℓ - 2) ^ 2 := by rfl

private theorem partialX_necklaceDenom_one (x y : ℂ) :
    partialX (necklaceDenom 1) x y = -1 - 2 * y * x := by
  rw [partialX_apply, show (fun z ↦ necklaceDenom 1 z y) = fun z ↦ 1 - z - y * z ^ 2 by
    funext z; simp [necklaceDenom_apply]]
  exact (show HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z - y * z ^ 2) (-1 - 2 * y * x) x by
    convert ((hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_id' x)).fun_sub
      ((hasDerivAt_pow 2 x).const_mul y) using 1; push_cast; ring).deriv

private theorem partialY_necklaceDenom_one (x y : ℂ) :
    partialY (necklaceDenom 1) x y = -x ^ 2 := by
  rw [partialY_apply, show (fun w ↦ necklaceDenom 1 x w) = fun w ↦ 1 - x - w * x ^ 2 by
    funext w; simp [necklaceDenom_apply]]
  exact (show HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - x - w * x ^ 2) (-x ^ 2) y by
    simpa [id_def] using (hasDerivAt_const y ((1 : ℂ) - x)).fun_sub
      ((hasDerivAt_id y).mul_const (x ^ 2))).deriv

private theorem partialXX_necklaceDenom_one (x y : ℂ) :
    partialXX (necklaceDenom 1) x y = -2 * y := by
  rw [partialXX_apply, show (fun z ↦ partialX (necklaceDenom 1) z y) = fun z ↦ -1 - 2 * y * z by
    funext z; exact partialX_necklaceDenom_one z y]
  exact (show HasDerivAt (fun z : ℂ ↦ (-1 : ℂ) - 2 * y * z) (-2 * y) x by
    simpa [id_def, mul_assoc] using (hasDerivAt_const x (-1 : ℂ)).fun_sub
      ((hasDerivAt_id x).const_mul (2 * y))).deriv

private theorem partialXY_necklaceDenom_one (x y : ℂ) :
    partialXY (necklaceDenom 1) x y = -2 * x := by
  rw [partialXY_apply, show (fun w ↦ partialX (necklaceDenom 1) x w) = fun w ↦ -1 - 2 * w * x by
    funext w; exact partialX_necklaceDenom_one x w]
  exact (show HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) - 2 * w * x) (-2 * x) y by
    simpa [id_def] using (hasDerivAt_const y (-1 : ℂ)).fun_sub
      (((hasDerivAt_id y).const_mul 2).mul_const x)).deriv

private theorem partialYY_necklaceDenom_one (x y : ℂ) :
    partialYY (necklaceDenom 1) x y = 0 := by
  rw [partialYY_apply, show (fun w ↦ partialY (necklaceDenom 1) x w) = fun _ ↦ -x ^ 2 by
    funext w; exact partialY_necklaceDenom_one x w, deriv_const]

private theorem ell_ne {ℓ : ℝ} (hℓ : 2 < ℓ) :
    (ℓ : ℂ) ≠ 0 ∧ (ℓ : ℂ) - 1 ≠ 0 ∧ (ℓ : ℂ) - 2 ≠ 0 :=
  ⟨Complex.ofReal_ne_zero.mpr (by linarith), by exact_mod_cast (show ℓ - 1 ≠ 0 by linarith),
    by exact_mod_cast (show ℓ - 2 ≠ 0 by linarith)⟩

/-- Exact first-order slope `χ₁ = (ℓ - 2)³ / (ℓ (ℓ - 1)²)` for `H₁` at `(p₁, q₁)`. -/
theorem chi1_necklaceDenom {ℓ : ℝ} (hℓ : 2 < ℓ) :
    chi1 (necklaceDenom 1) (necklaceCritP ℓ) (necklaceCritQ ℓ) =
      ((ℓ : ℂ) - 2) ^ 3 / ((ℓ : ℂ) * ((ℓ : ℂ) - 1) ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := ell_ne hℓ
  rw [chi1_apply, partialY_necklaceDenom_one, partialX_necklaceDenom_one,
    necklaceCritP_apply, necklaceCritQ_apply]; push_cast; field_simp [h0, h1, h2]; ring

/-- Exact curvature constant `χ₂ = -(2ℓ - 1)(ℓ - 2)⁵ / (ℓ³ (ℓ - 1)³)` for `H₁` at `(p₁, q₁)`. -/
theorem chi2_necklaceDenom {ℓ : ℝ} (hℓ : 2 < ℓ) :
    chi2 (necklaceDenom 1) (necklaceCritP ℓ) (necklaceCritQ ℓ) =
      -((2 * (ℓ : ℂ) - 1) * ((ℓ : ℂ) - 2) ^ 5) / ((ℓ : ℂ) ^ 3 * ((ℓ : ℂ) - 1) ^ 3) := by
  obtain ⟨h0, h1, h2⟩ := ell_ne hℓ
  rw [chi2_apply, chi1_necklaceDenom hℓ, partialX_necklaceDenom_one, partialXX_necklaceDenom_one,
    partialXY_necklaceDenom_one, partialYY_necklaceDenom_one, necklaceCritP_apply,
    necklaceCritQ_apply]; push_cast; field_simp [h0, h1, h2]; ring

/-- Exact saddle-point constant `M = -(ℓ - 2)⁵ / (ℓ³ (ℓ - 1))` for `H₁` at `(p₁, q₁)`. -/
theorem saddleM_necklaceDenom {ℓ : ℝ} (hℓ : 2 < ℓ) :
    saddleM (necklaceDenom 1) (necklaceCritP ℓ) (necklaceCritQ ℓ) (ℓ : ℂ) =
      -((ℓ : ℂ) - 2) ^ 5 / ((ℓ : ℂ) ^ 3 * ((ℓ : ℂ) - 1)) := by
  obtain ⟨h0, h1, h2⟩ := ell_ne hℓ
  rw [saddleM_apply, chi1_necklaceDenom hℓ, chi2_necklaceDenom hℓ,
    necklaceCritP_apply, necklaceCritQ_apply]; push_cast; field_simp [h0, h1, h2]; ring

/-- Exact value `-(q₁² M) = (ℓ - 1)(ℓ - 2) / ℓ³` for `H₁` at `(p₁, q₁)`. -/
theorem neg_q_sq_mul_saddleM_necklaceDenom {ℓ : ℝ} (hℓ : 2 < ℓ) :
    -((necklaceCritQ ℓ : ℂ) ^ 2 *
        saddleM (necklaceDenom 1) (necklaceCritP ℓ) (necklaceCritQ ℓ) (ℓ : ℂ)) =
      (((ℓ : ℂ) - 1) * ((ℓ : ℂ) - 2)) / (ℓ : ℂ) ^ 3 := by
  obtain ⟨h0, h1, h2⟩ := ell_ne hℓ
  rw [saddleM_necklaceDenom hℓ, necklaceCritQ_apply]; push_cast; field_simp [h0, h1, h2]

/-- Verification of all `SmoothMinimalCritical` hypotheses for `H₁(x, y) = 1 - x - y x²` at
`(p₁(ℓ), q₁(ℓ))` in direction `ℓ > 2`. -/
theorem smoothMinimalCritical_necklaceDenom {ℓ : ℝ} (hℓ : 2 < ℓ) :
    SmoothMinimalCritical (necklaceDenom 1) (necklaceCritP ℓ) (necklaceCritQ ℓ) ℓ 1
      (necklaceCritQ ℓ + 1) := by
  have hp_pos : 0 < necklaceCritP ℓ := div_pos (by linarith) (by linarith)
  have hq_pos : 0 < necklaceCritQ ℓ := div_pos (by linarith) (sq_pos_of_pos (by linarith))
  obtain ⟨hℓ0, hℓ1, hℓ2⟩ := ell_ne hℓ
  have hsum_pq : necklaceCritP ℓ + necklaceCritQ ℓ * necklaceCritP ℓ ^ 2 = 1 := by
    rw [necklaceCritP_apply, necklaceCritQ_apply]
    field_simp [show ℓ - 1 ≠ 0 by linarith, show ℓ - 2 ≠ 0 by linarith]; ring
  refine
    { p_pos := hp_pos, p_lt := (div_lt_one (by linarith)).mpr (by linarith), q_pos := hq_pos
      q_lt := by linarith, lam_pos := by linarith
      analyticOn := fun _ _ ↦ (analyticAt_const.fun_sub (analyticAt_fst.pow 1)).fun_sub
        ((analyticAt_snd.pow 1).fun_mul (analyticAt_fst.pow 2))
      realOn := fun _ _ _ _ ↦ by simp [necklaceDenom_apply, pow_one, mul_im, pow_two]
      H_zero_zero_pos := by simp [necklaceDenom_apply]
      H_crit_zero := by
        rw [necklaceDenom_apply, pow_one, pow_one]
        exact_mod_cast (show (1 : ℝ) - necklaceCritP ℓ - necklaceCritQ ℓ * necklaceCritP ℓ ^ 2 = 0
          by linarith)
      strictly_minimal := fun x y hx hy hzero ↦ by
        rw [necklaceDenom_apply, pow_one, pow_one] at hzero
        have h1 : x + y * x ^ 2 = 1 := by linear_combination -hzero
        have hre : x.re + (y * x ^ 2).re = 1 := by simpa using congrArg Complex.re h1
        have h2re : (y * x ^ 2).re ≤ ‖y‖ * ‖x‖ ^ 2 := by
          have h := Complex.re_le_norm (y * x ^ 2); rwa [norm_mul, norm_pow] at h
        have h3 : ‖y‖ * ‖x‖ ^ 2 ≤ necklaceCritQ ℓ * necklaceCritP ℓ ^ 2 :=
          mul_le_mul hy (pow_le_pow_left₀ (norm_nonneg x) hx 2) (sq_nonneg _) hq_pos.le
        have hx_re : x.re = necklaceCritP ℓ := by linarith [Complex.re_le_norm x]
        have hx_norm : ‖x‖ = necklaceCritP ℓ := by linarith [Complex.re_le_norm x]
        have hx_im : x.im = 0 := by
          have hsq : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          nlinarith
        have hx_eq : x = (necklaceCritP ℓ : ℂ) := Complex.ext hx_re hx_im
        refine ⟨hx_eq, mul_right_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp_pos.ne')) ?_⟩
        rw [hx_eq] at h1
        have hsumC : (necklaceCritP ℓ : ℂ) + (necklaceCritQ ℓ : ℂ) * (necklaceCritP ℓ : ℂ) ^ 2 =
            1 := by exact_mod_cast hsum_pq
        linear_combination h1 - hsumC
      partialX_ne_zero := by
        rw [partialX_necklaceDenom_one, necklaceCritP_apply, necklaceCritQ_apply,
          show (-1 : ℂ) - 2 * (((ℓ - 1) / (ℓ - 2) ^ 2 : ℝ) : ℂ) *
            (((ℓ - 2) / (ℓ - 1) : ℝ) : ℂ) = -(ℓ : ℂ) / ((ℓ : ℂ) - 2) by
            push_cast; field_simp [hℓ1, hℓ2]; ring]
        exact div_ne_zero (neg_ne_zero.mpr hℓ0) hℓ2
      crit_eq := by
        rw [partialX_necklaceDenom_one, partialY_necklaceDenom_one,
          necklaceCritP_apply, necklaceCritQ_apply]; push_cast; field_simp [hℓ1, hℓ2]; ring
      saddleM_ne_zero := by
        rw [saddleM_necklaceDenom hℓ]
        exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 5 hℓ2))
          (mul_ne_zero (pow_ne_zero 3 hℓ0) hℓ1) }

/-- Decomposition `[x^r y^s] N(x, y) = -[x^r y^s] log H₁(x, y) + [x^r y^s] tail(x, y)` for
`s ≥ 1` (`\label{eg:Necklace}`, L161). -/
theorem bivarCoeff_necklaceGF_eq_neg_logH_add_tail {r s : ℕ} (hs : 1 ≤ s) {ℓ : ℝ} (hℓ : 2 < ℓ) :
    bivarCoeff necklaceGF r s =
      -bivarCoeff (logHIntegrand (necklaceDenom 1) 0 1) r s + bivarCoeff necklaceTail r s := by
  have hsmc := smoothMinimalCritical_necklaceDenom hℓ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hsmc.branchLogH_eq_log_eventually
  let ρ : ℝ := min (min (ε / 2) (1 / 4)) (min (necklaceCritP ℓ) (necklaceCritQ ℓ))
  have hρ_pos : 0 < ρ := lt_min (lt_min (by linarith) (by norm_num)) (lt_min hsmc.p_pos hsmc.q_pos)
  have hρ4 : ρ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have htail_an : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ necklaceTail z.1 z.2)
      (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) :=
    analyticOnNhd_necklaceTail hρ_pos (hρ4.trans_lt (by norm_num)) hρ_pos (by
      have := pow_le_pow_left₀ hρ_pos.le hρ4 2; have := pow_le_pow_left₀ hρ_pos.le hρ4 4; nlinarith)
  have hlog1_an : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ Complex.log (1 - z.1))
      (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) := by
    rintro ⟨x, _⟩ ⟨hx, _⟩; rw [mem_ball, dist_zero_right] at hx
    exact (analyticAt_const.fun_sub analyticAt_fst).clog <| Complex.mem_slitPlane_iff.mpr <|
      Or.inl <| by have := Complex.re_le_norm x; simp only [sub_re, one_re]; linarith
  have hlogH_an : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ logHIntegrand (necklaceDenom 1) 0 1 z.1 z.2)
      (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) :=
    (hsmc.analyticOnNhd_logHIntegrand 0 1).mono (Set.prod_mono
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))))
  have heq : ∀ x ∈ Metric.ball (0 : ℂ) ρ, ∀ y ∈ Metric.ball (0 : ℂ) ρ,
      necklaceGF x y = Complex.log (1 - x) - logHIntegrand (necklaceDenom 1) 0 1 x y +
        necklaceTail x y := fun x hx y hy ↦ by
    rw [mem_ball, dist_zero_right] at hx hy
    have hsum_t : Summable (fun k : ℕ ↦ necklaceTerm k x y) := Summable.of_norm <|
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        simpa using (norm_necklaceTerm_shift_le (k₀ := 0) (r₁ := 1 / 4) (r₂ := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) k (hx.le.trans hρ4)
          (hy.le.trans (hρ4.trans (by norm_num)))).2.2.2)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2 * (1 / 4) ^ 2)
          (by norm_num)).mul_left _)
    rw [necklaceGF_apply, hsum_t.tsum_eq_zero_add, ← necklaceTail_apply]; congr 1
    have hdist : dist (x, y) ((0 : ℂ), (0 : ℂ)) < ε := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact (max_lt hx hy).trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans
        (by linarith))
    have hbr : logHIntegrand (necklaceDenom 1) 0 1 x y = Complex.log (necklaceDenom 1 x y) := by
      simp only [logHIntegrand_apply, neg_zero, zero_mul, Complex.exp_zero, one_mul, pow_one]
      exact hball hdist
    rw [hbr, necklaceTerm_apply, zero_add, Nat.totient_one, Nat.cast_one, div_one, one_mul, pow_one]
    have hre1 : 0 < (1 - x).re := by
      have := Complex.re_le_norm x; simp only [sub_re, one_re]; linarith
    have hre2 : 0 < (necklaceDenom 1 x y).re := by
      have h1 : ‖x + y * x ^ 2‖ ≤ ‖x‖ + ‖y‖ * ‖x‖ ^ 2 := by
        have h := norm_add_le x (y * x ^ 2); rwa [norm_mul, norm_pow] at h
      have h3 := Complex.re_le_norm (x + y * x ^ 2)
      have h4 : (necklaceDenom 1 x y).re = 1 - (x + y * x ^ 2).re := by
        simp [necklaceDenom_apply, pow_one]; ring
      nlinarith [norm_nonneg x, norm_nonneg y]
    have harg1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1))
    have harg2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2))
    have hne1 : 1 - x ≠ 0 := fun h ↦ by rw [h, zero_re] at hre1; exact lt_irrefl 0 hre1
    have hne2 : necklaceDenom 1 x y ≠ 0 := fun h ↦ by
      rw [h, zero_re] at hre2; exact lt_irrefl 0 hre2
    rw [← show Complex.exp (Complex.log (1 - x) - Complex.log (necklaceDenom 1 x y)) =
        (1 - x) / necklaceDenom 1 x y by
        rw [Complex.exp_sub, Complex.exp_log hne1, Complex.exp_log hne2], Complex.log_exp] <;>
      simp only [sub_im, Complex.log_im] <;> linarith
  have hlog1_zero : bivarCoeff (fun x _ ↦ Complex.log (1 - x)) r s = 0 := by
    rw [bivarCoeff_apply]; obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [show ∀ x : ℂ, iteratedDeriv (s' + 1) (fun _ : ℂ ↦ Complex.log (1 - x)) 0 = 0 from
      fun x ↦ by rw [iteratedDeriv_succ']; simp]
  have hρ2 : 0 < ρ / 2 := half_pos hρ_pos; have hρ2_lt : ρ / 2 < ρ := half_lt_self hρ_pos
  have hcongr : bivarCoeff necklaceGF r s =
      bivarCoeff (fun x y ↦ Complex.log (1 - x) - logHIntegrand (necklaceDenom 1) 0 1 x y +
        necklaceTail x y) r s := by
    rw [bivarCoeff_apply, bivarCoeff_apply]; congr 1
    refine Filter.EventuallyEq.iteratedDeriv_eq r ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_pos)] with x hx
    refine Filter.EventuallyEq.iteratedDeriv_eq s ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ_pos)] with y hy; exact heq x hx y hy
  have hcomb_an : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ Complex.log (1 - z.1) -
      logHIntegrand (necklaceDenom 1) 0 1 z.1 z.2 + necklaceTail z.1 z.2)
      (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) :=
    fun z hz ↦ ((hlog1_an z hz).fun_sub (hlogH_an z hz)).fun_add (htail_an z hz)
  have h0 : -bivarCoeff (logHIntegrand (necklaceDenom 1) 0 1) r s + bivarCoeff necklaceTail r s =
      bivarCoeff (fun x _ ↦ Complex.log (1 - x)) r s -
        bivarCoeff (logHIntegrand (necklaceDenom 1) 0 1) r s + bivarCoeff necklaceTail r s := by
    rw [hlog1_zero, zero_sub]
  rw [hcongr, h0, bivarCoeff_eq_bivarTorusIntegral hρ2 hρ2_lt hρ2 hρ2_lt hcomb_an,
    bivarCoeff_eq_bivarTorusIntegral hρ2 hρ2_lt hρ2 hρ2_lt hlog1_an,
    bivarCoeff_eq_bivarTorusIntegral hρ2 hρ2_lt hρ2 hρ2_lt hlogH_an,
    bivarCoeff_eq_bivarTorusIntegral hρ2 hρ2_lt hρ2 hρ2_lt htail_an,
    bivarTorusIntegral_apply, bivarTorusIntegral_apply, bivarTorusIntegral_apply,
    bivarTorusIntegral_apply, ← mul_sub, ← mul_add]
  congr 1
  have ht1 := torusIntegrable_bivar (f := fun x _ ↦ Complex.log (1 - x))
    hρ2 hρ2_lt hρ2 hρ2_lt hlog1_an r s
  have ht2 := torusIntegrable_bivar hρ2 hρ2_lt hρ2 hρ2_lt hlogH_an r s
  have ht3 := torusIntegrable_bivar hρ2 hρ2_lt hρ2 hρ2_lt htail_an r s
  have ht12 : TorusIntegrable (fun z : Fin 2 → ℂ ↦
      Complex.log (1 - z 0) * (z 0) ^ (-((r : ℤ) + 1)) * (z 1) ^ (-((s : ℤ) + 1)) -
        logHIntegrand (necklaceDenom 1) 0 1 (z 0) (z 1) * (z 0) ^ (-((r : ℤ) + 1)) *
          (z 1) ^ (-((s : ℤ) + 1))) 0 ![ρ / 2, ρ / 2] := ht1.sub ht2
  rw [← torusIntegral_sub ht1 ht2, ← torusIntegral_add ht12 ht3]; congr 1; funext z; ring

/-- No denominator `H_k(x, y) = 1 - x^k - y^k x^{2k}` (`k ≥ 1`) has a non-smooth critical point
(`FPSAC-Logarithmic-arXiv.tex`, L159). -/
theorem no_nonsmooth_critical_necklaceDenom {k : ℕ} (hk : 1 ≤ k) (x y : ℂ) :
    ¬(necklaceDenom k x y = 0 ∧ partialX (necklaceDenom k) x y = 0 ∧
        partialY (necklaceDenom k) x y = 0) := by
  rintro ⟨hH, hX, hY⟩
  have hx0 : x ≠ 0 := fun hx ↦ by
    subst hx; simp [necklaceDenom_apply, zero_pow (by omega : k ≠ 0),
      zero_pow (by omega : 2 * k ≠ 0)] at hH
  have hdY : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - x ^ k - w ^ k * x ^ (2 * k))
      (-(k : ℂ) * y ^ (k - 1) * x ^ (2 * k)) y := by
    simpa [zero_sub, neg_mul] using
      (hasDerivAt_const y ((1 : ℂ) - x ^ k)).fun_sub ((hasDerivAt_pow k y).mul_const (x ^ (2 * k)))
  rw [partialY_apply, show (fun w ↦ necklaceDenom k x w) = fun w ↦ 1 - x ^ k - w ^ k * x ^ (2 * k)
    by funext w; rfl, hdY.deriv] at hY
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy_pow : y ^ (k - 1) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hY).resolve_right (pow_ne_zero _ hx0))).resolve_left
      (neg_ne_zero.mpr hkC)
  by_cases hk1 : k = 1; · subst hk1; simp at hy_pow
  have hy0 : y = 0 := eq_zero_of_pow_eq_zero hy_pow; subst hy0
  have hdX : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z ^ k) (-(k : ℂ) * x ^ (k - 1)) x := by
    simpa [zero_sub, neg_mul] using (hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_pow k x)
  rw [partialX_apply, show (fun z ↦ necklaceDenom k z 0) = fun z ↦ (1 : ℂ) - z ^ k by
    funext z; rw [necklaceDenom_apply, zero_pow (by omega), zero_mul, sub_zero], hdX.deriv] at hX
  exact (mul_ne_zero (neg_ne_zero.mpr hkC) (pow_ne_zero _ hx0)) hX

/-- Strict exponential dominance of the `k = 1` critical point over all `k ≥ 2` critical points
(`FPSAC-Logarithmic-arXiv.tex`, L160). -/
theorem necklace_crit_growth_strict_max {ℓ : ℝ} (hℓ : 2 < ℓ) {k : ℕ} (hk : 2 ≤ k) :
    necklaceCritP ℓ ^ ℓ * necklaceCritQ ℓ <
      (necklaceCritP ℓ ^ ((1 : ℝ) / k)) ^ ℓ * necklaceCritQ ℓ ^ ((1 : ℝ) / k) := by
  have hp_pos : 0 < necklaceCritP ℓ := div_pos (by linarith) (by linarith)
  have hp_lt : necklaceCritP ℓ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_pos : 0 < necklaceCritQ ℓ := div_pos (by linarith) (sq_pos_of_pos (by linarith))
  have hB_lt : necklaceCritP ℓ ^ ℓ * necklaceCritQ ℓ < 1 := by
    have hsplit : necklaceCritP ℓ ^ ℓ * necklaceCritQ ℓ =
        necklaceCritP ℓ ^ (ℓ - 2) * (necklaceCritP ℓ ^ (2 : ℝ) * necklaceCritQ ℓ) := by
      rw [← mul_assoc, ← Real.rpow_add hp_pos, sub_add_cancel]
    have h2 : necklaceCritP ℓ ^ (2 : ℝ) * necklaceCritQ ℓ = 1 / (ℓ - 1) := by
      rw [Real.rpow_two, necklaceCritP_apply, necklaceCritQ_apply]
      field_simp [show ℓ - 1 ≠ 0 by linarith, show ℓ - 2 ≠ 0 by linarith]
    rw [hsplit, h2]
    exact (mul_lt_mul_of_pos_right (Real.rpow_lt_one hp_pos.le hp_lt (by linarith))
      (div_pos one_pos (by linarith))).trans
      (by rw [one_mul]; exact (div_lt_one (by linarith)).mpr (by linarith))
  have hexp_lt : (1 : ℝ) / k < 1 := (div_lt_one (by exact_mod_cast (show 0 < k by omega))).mpr
    (by exact_mod_cast (show 1 < k by omega))
  have hlt := Real.rpow_lt_rpow_of_exponent_gt
    (mul_pos (Real.rpow_pos_of_pos hp_pos ℓ) hq_pos) hB_lt hexp_lt
  rw [Real.rpow_one] at hlt
  refine hlt.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hp_pos.le ℓ) hq_pos.le,
    ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, mul_comm ℓ]

/-- Exponential tail bound for `[x^r y^s] necklaceTail`: there exist radii `r₁ > p₁(ℓ)` and
`r₂ > q₁(ℓ)` and `C ≥ 0` such that `‖[x^r y^s] necklaceTail‖ ≤ C * r₁^{-r} * r₂^{-s}`. -/
theorem exists_exp_bound_bivarCoeff_necklaceTail {ℓ : ℝ} (hℓ : 2 < ℓ) :
    ∃ r₁ r₂ C : ℝ, necklaceCritP ℓ < r₁ ∧ r₁ < 1 ∧ necklaceCritQ ℓ < r₂ ∧ 0 ≤ C ∧
      ∀ r s : ℕ, ‖bivarCoeff necklaceTail r s‖ ≤ C * r₁ ^ (-(r : ℤ)) * r₂ ^ (-(s : ℤ)) := by
  set p₁ := necklaceCritP ℓ; set q₁ := necklaceCritQ ℓ
  have hp_pos : 0 < p₁ := div_pos (by linarith) (by linarith)
  have hp_lt : p₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_pos : 0 < q₁ := div_pos (by linarith) (sq_pos_of_pos (by linarith))
  have hpq : p₁ + q₁ * p₁ ^ 2 = 1 := by
    dsimp [p₁, q₁]; rw [necklaceCritP_apply, necklaceCritQ_apply]
    field_simp [show ℓ - 1 ≠ 0 by linarith, show ℓ - 2 ≠ 0 by linarith]; ring
  have hstrict : p₁ ^ 2 + q₁ ^ 2 * p₁ ^ 4 < 1 := by
    have : q₁ ^ 2 * p₁ ^ 4 = (1 - p₁) ^ 2 := by
      calc q₁ ^ 2 * p₁ ^ 4 = (q₁ * p₁ ^ 2) ^ 2 := by ring
        _ = (1 - p₁) ^ 2 := by rw [show q₁ * p₁ ^ 2 = 1 - p₁ by linarith]
    rw [this]; nlinarith
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp <|
    (show ContinuousAt (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2 * z.1 ^ 4) (p₁, q₁) by
      fun_prop).eventually (gt_mem_nhds hstrict)
  let η : ℝ := min (δ / 2) ((1 - p₁) / 2); have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  let ρ₁ : ℝ := p₁ + η; let ρ₂ : ℝ := q₁ + η
  have hρ₁_lt : ρ₁ < 1 := by have := min_le_right (δ / 2) ((1 - p₁) / 2); dsimp [ρ₁, η]; linarith
  have htail_an := analyticOnNhd_necklaceTail (by linarith : 0 < ρ₁) hρ₁_lt (by linarith : 0 < ρ₂)
    (hδ_lt (y := (ρ₁, ρ₂)) <| by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, show |ρ₁ - p₁| = η by
        dsimp [ρ₁]; rw [add_sub_cancel_left, abs_of_pos hη_pos], show |ρ₂ - q₁| = η by
        dsimp [ρ₂]; rw [add_sub_cancel_left, abs_of_pos hη_pos], max_self]
      exact (min_le_left _ _).trans_lt (by linarith))
  let r₁ : ℝ := (p₁ + ρ₁) / 2; let r₂ : ℝ := (q₁ + ρ₂) / 2
  have hr₁_gt : p₁ < r₁ := by dsimp [r₁, ρ₁]; linarith
  have hr₁_lt : r₁ < ρ₁ := by dsimp [r₁, ρ₁]; linarith
  have hr₂_gt : q₁ < r₂ := by dsimp [r₂, ρ₂]; linarith
  have hr₂_lt : r₂ < ρ₂ := by dsimp [r₂, ρ₂]; linarith
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) r₁).prod
    (isCompact_closedBall (0 : ℂ) r₂)).exists_bound_of_continuousOn
    (htail_an.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball hr₁_lt)
      (Metric.closedBall_subset_ball hr₂_lt)))
  exact ⟨r₁, r₂, max M 0, hr₁_gt, hr₁_lt.trans hρ₁_lt, hr₂_gt, le_max_right M 0, fun r s ↦
    norm_bivarCoeff_le (hp_pos.trans hr₁_gt) hr₁_lt (hq_pos.trans hr₂_gt) hr₂_lt htail_an
      (fun a ha b hb ↦ (hM (a, b) ⟨Metric.sphere_subset_closedBall ha,
        Metric.sphere_subset_closedBall hb⟩).trans (le_max_left M 0)) r s⟩

end Papers.arxiv_2405_08133
