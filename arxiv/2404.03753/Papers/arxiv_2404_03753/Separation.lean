module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxiao Li, Charlie Liu, Jonathan Chung,
   Zhengyang Lu, Piyush Jha, Vijay Ganesh, "A Reinforcement Learning based Reset Policy for CDCL
   SAT Solvers", arXiv:2404.03753, https://arxiv.org/abs/2404.03753. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03753.PitfallEntry
public import Papers.arxiv_2404_03753.PitfallUpper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Section 4.1: Exponential Separation Results for Full and Partial Resets

This module establishes the finite-space probabilistic bounds and proves every theorem,
observation, and corollary of Section 4.1 of Li et al. (`arXiv:2404.03753`, `main.tex:230-280`)
on `pitfallFormula m` unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2404_03753.uniformProb`: exact uniform probability over any finite sample space.
- `Papers.arxiv_2404_03753.padStream`: pads a finite tuple of `T` reset permutations into an
  infinite stream `ℕ → Equiv.Perm (Fin N)`.
- `Papers.arxiv_2404_03753.SolvedWithin`: predicate asserting that `runSolver` returns `.unsat c`
  within budget `T`.

## Main results

- `Papers.arxiv_2404_03753.vinyals_theorem` (`thm:vinyals20hard`, `main.tex:234-236`): pitfall
  formulas admit linear-size `4 * m + 1` resolution refutations, yet CDCL+VSIDS+restarts fails to
  solve them within any sub-`2 ^ (m / 24)` budget except with exponentially small probability
  `≤ (3 / 4) ^ (m - 2)`.
- `Papers.arxiv_2404_03753.li_et_al_theorem` (`thm:li`, `main.tex:242-244`): CDCL+VSIDS+full
  resets solves `pitfallFormula m` in polynomial time `4 * m * N + 2` conflicts except with
  exponentially small probability `≤ exp (-m)`.
- `Papers.arxiv_2404_03753.corollary_restarts_weaker_than_fullReset` (Corollary 1,
  `main.tex:248-250`): CDCL+VSIDS+restarts is exponentially weaker than CDCL+VSIDS+full resets.
- `Papers.arxiv_2404_03753.observation_partialReset_upper_const` (`obs:partial_upper`,
  `main.tex:255-257`): `O(1)`-partial resets solve `pitfallFormula m` in polynomial time with
  probability `≥ 1 - exp (-m)`.
- `Papers.arxiv_2404_03753.observation_partialReset_upper_log` (`obs:partial_upper`,
  `main.tex:255-257`): `O(log N)`-partial resets solve `pitfallFormula m` in quasi-polynomial time
  `(2 * N + 1) ^ (C * log₂ N) + 4 * m * N + 1` with probability `≥ 1 - exp (-m)`.
- `Papers.arxiv_2404_03753.observation_partialReset_lower` (`obs:partial_lower`,
  `main.tex:265-267`): `Ω(N)`-partial resets (`k ≥ hardCount m + 2 * m`) require exponential time
  except with probability `≤ (3 / 4) ^ (m - 2)`.
- `Papers.arxiv_2404_03753.corollary_restarts_weaker_than_partialReset` (Corollary 2,
  `main.tex:271-273`): there exists `k ∈ (0, N]` (`k = 1`) where restarts are exponentially weaker
  than `k`-partial resets.
- `Papers.arxiv_2404_03753.corollary_fullReset_stronger_than_partialReset` (Corollary 3,
  `main.tex:275-277`): there exists `k ∈ (0, N]` (`k = hardCount m + 2 * m`) where full resets are
  exponentially stronger than `k`-partial resets.
- `Papers.arxiv_2404_03753.nonvacuity_pitfall_separation`: unconditional non-degenerate witness
  at `m = 4`.
-/

namespace Papers.arxiv_2404_03753

open Cslib.Logic.PL

public section

/-! ### Finite uniform probability and stream padding -/

/-- Exact uniform probability of an event `P` over a finite sample space `α`. -/
noncomputable def uniformProb {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
  ((@Finset.filter α P (Classical.decPred P) Finset.univ).card : ℝ) / (Fintype.card α : ℝ)

/-- Evaluates `uniformProb` using any local `DecidablePred` instance. -/
theorem uniformProb_eq_div {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold uniformProb
  congr 1
  congr 1
  congr 1
  ext a
  simp

/-- Pad a finite tuple of `T` reset permutations into an infinite stream `ℕ → Equiv.Perm (Fin N)`.
-/
def padStream {N T : ℕ} (σ : Fin T → Equiv.Perm (Fin N)) (t : ℕ) : Equiv.Perm (Fin N) :=
  if h : t < T then σ ⟨t, h⟩ else Equiv.refl (Fin N)

/-- `padStream σ t` equals `σ ⟨t, h⟩` when `t < T`. -/
theorem padStream_of_lt {N T : ℕ} (σ : Fin T → Equiv.Perm (Fin N)) {t : ℕ} (ht : t < T) :
    padStream σ t = σ ⟨t, ht⟩ := by
  simp [padStream, ht]

/-- Predicate asserting that `runSolver` proves unsatisfiability within budget `T`. -/
def SolvedWithin {N : ℕ} (pol : ResetPolicy) (T : ℕ) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) : Prop :=
  ∃ c, runSolver pol T S₀ πs = .unsat c

/-- Characterization of `SolvedWithin`. -/
theorem solvedWithin_iff {N : ℕ} {pol : ResetPolicy} {T : ℕ} {S₀ : SolverState N}
    {πs : ℕ → Equiv.Perm (Fin N)} :
    SolvedWithin pol T S₀ πs ↔ ∃ c, runSolver pol T S₀ πs = .unsat c := Iff.rfl

/-- `uniformProb` is monotone with respect to event implication. -/
theorem uniformProb_mono {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    uniformProb P ≤ uniformProb Q := by
  classical
  rw [uniformProb_eq_div P, uniformProb_eq_div Q]
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact h a ha
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)

/-- `uniformProb` is invariant under bijections matching events. -/
theorem uniformProb_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} {Q : β → Prop} (e : α ≃ β) (h : ∀ a, P a ↔ Q (e a)) :
    uniformProb P = uniformProb Q := by
  classical
  rw [uniformProb_eq_div P, uniformProb_eq_div Q, Fintype.card_congr e]
  congr 1
  have hcard : (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    refine Finset.card_nbij e ?_ (fun _ _ _ _ heq => e.injective heq) ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (h a).mp ha
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (h (e.symm b)).mpr (by rwa [e.apply_symm_apply])
  exact_mod_cast hcard

/-- Complement rule for `uniformProb` on a nonempty finite type. -/
theorem uniformProb_not {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    uniformProb (fun a => ¬ P a) = 1 - uniformProb P := by
  classical
  rw [uniformProb_eq_div (fun a => ¬ P a), uniformProb_eq_div P]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  have hadd : (Finset.univ.filter P).card + (Finset.univ.filter fun a => ¬ P a).card =
      Fintype.card α := by
    simpa [Finset.card_univ] using Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  have haddR : ((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter fun a => ¬ P a).card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast hadd
  have hne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hpos
  field_simp [hne]
  linarith

/-- Product lifting for the second coordinate: if `∀ a, q ≤ uniformProb (Q a)`, then
`q ≤ uniformProb (fun x : α × β => Q x.1 x.2)`. -/
theorem uniformProb_prod_ge {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {Q : α → β → Prop} {q : ℝ} (h : ∀ a, q ≤ uniformProb (Q a)) :
    q ≤ uniformProb (fun x : α × β => Q x.1 x.2) := by
  classical
  rw [uniformProb_eq_div (fun x : α × β => Q x.1 x.2)]
  have hsum : ((Finset.univ.filter fun x : α × β => Q x.1 x.2).card : ℝ) =
      ∑ a : α, ((Finset.univ.filter (Q a)).card : ℝ) := by
    have hnat : (Finset.univ.filter fun x : α × β => Q x.1 x.2).card =
        ∑ a : α, (Finset.univ.filter (Q a)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
    exact_mod_cast hnat
  have ha_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by positivity
  rw [hsum, Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (mul_pos ha_pos hb_pos)]
  have hterm : ∀ a : α, q * (Fintype.card β : ℝ) ≤ ((Finset.univ.filter (Q a)).card : ℝ) := by
    intro a; have ha := h a; rwa [uniformProb_eq_div (Q a), le_div_iff₀ hb_pos] at ha
  calc
    q * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))
      = ∑ _a : α, q * (Fintype.card β : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a : α, ((Finset.univ.filter (Q a)).card : ℝ) := Finset.sum_le_sum fun a _ => hterm a

/-- Product lifting for an upper bound over the first coordinate on `α × β`: if
`∀ b, uniformProb (fun a => Q a b) ≤ p`, then `uniformProb (fun x : α × β => Q x.1 x.2) ≤ p`. -/
theorem uniformProb_prod_le_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {Q : α → β → Prop} {p : ℝ} (h : ∀ b, uniformProb (fun a => Q a b) ≤ p) :
    uniformProb (fun x : α × β => Q x.1 x.2) ≤ p := by
  classical
  rw [uniformProb_eq_div (fun x : α × β => Q x.1 x.2)]
  have hsum : ((Finset.univ.filter fun x : α × β => Q x.1 x.2).card : ℝ) =
      ∑ b : β, ((Finset.univ.filter fun a => Q a b).card : ℝ) := by
    have hnat : (Finset.univ.filter fun x : α × β => Q x.1 x.2).card =
        ∑ b : β, (Finset.univ.filter fun a => Q a b).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
    exact_mod_cast hnat
  have ha_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by positivity
  rw [hsum, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos ha_pos hb_pos)]
  have hterm : ∀ b : β, ((Finset.univ.filter fun a => Q a b).card : ℝ) ≤
      p * (Fintype.card α : ℝ) := by
    intro b; have hb := h b; rwa [uniformProb_eq_div (fun a => Q a b), div_le_iff₀ ha_pos] at hb
  calc
    ∑ b : β, ((Finset.univ.filter fun a => Q a b).card : ℝ)
      ≤ ∑ _b : β, p * (Fintype.card α : ℝ) := Finset.sum_le_sum fun b _ => hterm b
    _ = p * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Dropping an unused second factor from a product preserves `uniformProb`. -/
theorem uniformProb_fst_eq {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    uniformProb (fun x : α × β => P x.1) = uniformProb P := by
  classical
  rw [uniformProb_eq_div (fun x : α × β => P x.1), uniformProb_eq_div P]
  have hcard : (Finset.univ.filter fun x : α × β => P x.1).card =
      (Finset.univ.filter P).card * Fintype.card β := by
    have heq : (Finset.univ.filter fun x : α × β => P x.1) =
        (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by
      ext ⟨a, b⟩; simp
    rw [heq, Finset.card_product, Finset.card_univ]
  rw [hcard, Fintype.card_prod]
  push_cast
  have hb : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hb]

/-! ### Exact permutation counting bounds -/

/-- Exact step inequality for permutations avoiding a bad subset in their first `r` positions:
if `Good : Finset (Fin N)` has size `g`, then the fraction of `π : Equiv.Perm (Fin N)` mapping
every `k < r` into `Good` is at most `(g / N) ^ r`. -/
theorem uniformProb_perm_prefix_mem_le {N : ℕ} (hN : 0 < N) (Good : Finset (Fin N)) (r : ℕ)
    (hr : r ≤ N) :
    uniformProb (fun π : Equiv.Perm (Fin N) => ∀ i : Fin N, i.1 < r → π i ∈ Good) ≤
      ((Good.card : ℝ) / (N : ℝ)) ^ r := by
  classical
  set A : ℕ → Finset (Equiv.Perm (Fin N)) := fun s =>
    Finset.univ.filter fun π : Equiv.Perm (Fin N) => ∀ i : Fin N, i.1 < s → π i ∈ Good
  have hstep : ∀ s, s < N → (A (s + 1)).card * N ≤ (A s).card * Good.card := by
    intro s hs
    let idx : Fin N := ⟨s, hs⟩
    let Y : Finset (Fin N) := Finset.univ.filter fun y : Fin N => s ≤ y.1
    have hY_card : Y.card = N - s := by
      have himg : Y.image Fin.val = Finset.Ico s N := by
        ext k
        simp only [Y, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    let B : Finset (Equiv.Perm (Fin N) × Fin N) :=
      (A s ×ˢ Y).filter fun p => p.1 p.2 ∈ Good
    have hbij : (A (s + 1) ×ˢ Y).card = B.card := by
      refine Finset.card_nbij (fun p => (p.1 * Equiv.swap idx p.2, p.2)) ?_ ?_ ?_
      · intro ⟨π', y⟩ hp
        simp only [Finset.mem_coe, Finset.mem_product, A, Y, B, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp ⊢
        refine ⟨⟨?_, hp.2⟩, ?_⟩
        · intro i hi
          have hne1 : i ≠ idx := fun h => by subst h; dsimp [idx] at hi; omega
          have hne2 : i ≠ y := fun h => by subst h; omega
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          exact hp.1 i (by omega)
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          exact hp.1 idx (by dsimp [idx]; omega)
      · intro ⟨π₁, y₁⟩ _ ⟨π₂, y₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hπ, rfl⟩
        exact Prod.ext (mul_right_cancel hπ) rfl
      · intro ⟨π, y⟩ hp
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_product, A, Y,
          Finset.mem_univ, true_and] at hp
        refine ⟨(π * Equiv.swap idx y, y), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_product, A, Y, Finset.mem_filter,
            Finset.mem_univ, true_and]
          refine ⟨?_, hp.1.2⟩
          intro i hi
          by_cases his : i.1 < s
          · have hne1 : i ≠ idx := fun h => by subst h; dsimp [idx] at his; omega
            have hne2 : i ≠ y := fun h => by subst h; omega
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            exact hp.1.1 i his
          · have hix : i = idx := Fin.ext (by dsimp [idx]; omega)
            rw [hix, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
            exact hp.2
        · simp [mul_assoc]
    have hB_le : B.card ≤ (A s).card * (Good.card - s) := by
      have hB_sum : B.card = ∑ π ∈ A s, (Y.filter fun y => π y ∈ Good).card := by
        let fiber : Equiv.Perm (Fin N) → Finset (Equiv.Perm (Fin N) × Fin N) := fun π =>
          (Y.filter fun y => π y ∈ Good).image fun y => (π, y)
        have hBeq : B = (A s).biUnion fiber := by
          ext ⟨π, y⟩
          simp only [B, fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hπ, hy⟩, hg⟩; exact ⟨π, hπ, y, ⟨hy, hg⟩, rfl, rfl⟩
          · rintro ⟨_, hπ, _, ⟨hy, hg⟩, rfl, rfl⟩; exact ⟨⟨hπ, hy⟩, hg⟩
        rw [hBeq, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun π _ => ?_
          exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        · intro π₁ _ π₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left, fiber, Finset.mem_image]
          rintro p ⟨y₁, _, rfl⟩ ⟨y₂, _, h⟩
          exact hne (Prod.mk.inj h).1.symm
      rw [hB_sum]
      calc
        ∑ π ∈ A s, (Y.filter fun y => π y ∈ Good).card
          ≤ ∑ _π ∈ A s, (Good.card - s) := by
            refine Finset.sum_le_sum fun π hπ => ?_
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
            let prev : Finset (Fin N) :=
              (Finset.univ.filter fun i : Fin N => i.1 < s).image π
            have hprev_sub : prev ⊆ Good := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact hπ i hi
            have hprev_card : prev.card = s := by
              rw [Finset.card_image_of_injective _ π.injective]
              have himg : (Finset.univ.filter fun i : Fin N => i.1 < s).image Fin.val =
                  Finset.range s := by
                ext k
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_range]
                constructor
                · rintro ⟨i, hi, rfl⟩; exact hi
                · intro hk; exact ⟨⟨k, lt_trans hk hs⟩, hk, rfl⟩
              rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
            have himg_sub : (Y.filter fun y => π y ∈ Good).image π ⊆ Good \ prev := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              rw [Finset.mem_sdiff]
              refine ⟨hy.2, ?_⟩
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hiy : i = y := π.injective heq
              subst hiy
              omega
            have hcard_le := Finset.card_le_card himg_sub
            rw [Finset.card_image_of_injective _ π.injective,
              Finset.card_sdiff_of_subset hprev_sub, hprev_card] at hcard_le
            exact hcard_le
        _ = (A s).card * (Good.card - s) := by simp
    have hmul1 : (A (s + 1)).card * (N - s) ≤ (A s).card * (Good.card - s) := by
      have hprod := Finset.card_product (A (s + 1)) Y
      rw [hY_card] at hprod
      omega
    have hgN : Good.card ≤ N := by
      have := Finset.card_le_univ Good
      rwa [Fintype.card_fin] at this
    by_cases hgs : s ≤ Good.card
    · have hcross : (Good.card - s) * N ≤ Good.card * (N - s) := by
        zify [hgs, le_of_lt hs]
        nlinarith
      have h1 : (A (s + 1)).card * N * (N - s) ≤ (A s).card * Good.card * (N - s) := by
        calc
          (A (s + 1)).card * N * (N - s)
            = ((A (s + 1)).card * (N - s)) * N := by ring
          _ ≤ ((A s).card * (Good.card - s)) * N := Nat.mul_le_mul_right N hmul1
          _ = (A s).card * ((Good.card - s) * N) := by ring
          _ ≤ (A s).card * (Good.card * (N - s)) := Nat.mul_le_mul_left _ hcross
          _ = (A s).card * Good.card * (N - s) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    · have hzero : Good.card - s = 0 := by omega
      rw [hzero, mul_zero] at hmul1
      have hA0 : (A (s + 1)).card = 0 := by
        rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hmul1) with h1 | h2
        · exact h1
        · omega
      rw [hA0, zero_mul]
      exact Nat.zero_le _
  have hreal : ∀ s ≤ N,
      ((A s).card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≤
        ((Good.card : ℝ) / (N : ℝ)) ^ s := by
    intro s
    induction s with
    | zero =>
      intro _
      have hA0 : A 0 = Finset.univ := by ext π; simp [A]
      rw [hA0, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), pow_zero]
    | succ s ih =>
      intro hs
      have hst : ((A (s + 1)).card : ℝ) * (N : ℝ) ≤ ((A s).card : ℝ) * (Good.card : ℝ) := by
        exact_mod_cast hstep s (by omega)
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hCpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by positivity
      have hstepR : ((A (s + 1)).card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≤
          (((A s).card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) *
            ((Good.card : ℝ) / (N : ℝ)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ hCpos (mul_pos hCpos hNpos)]
        nlinarith
      calc
        ((A (s + 1)).card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)
          ≤ (((A s).card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) *
              ((Good.card : ℝ) / (N : ℝ)) := hstepR
        _ ≤ ((Good.card : ℝ) / (N : ℝ)) ^ s * ((Good.card : ℝ) / (N : ℝ)) := by
            gcongr
            exact ih (by omega)
        _ = ((Good.card : ℝ) / (N : ℝ)) ^ (s + 1) := by rw [pow_succ]
  rw [uniformProb_eq_div]
  exact hreal r hr

/-- **Exponential prefix-avoidance tail on `pitfallFormula m`**: for every `m ≥ 4`, the probability
over uniform `π₀ : Equiv.Perm (Fin (pitfallNumVars m))` that NO pitfall trigger variable lies among
the first `m - 2` positions is at most `(3 / 4) ^ (m - 2)`. -/
theorem uniformProb_no_pitfall_in_prefix_le {m : ℕ} (hm : 4 ≤ m) :
    uniformProb (fun π₀ : Equiv.Perm (Fin (pitfallNumVars m)) =>
      ∀ j : Fin (hardCount m), m - 2 ≤ (π₀ (pitfallVar m j)).1) ≤ (3 / 4 : ℝ) ^ (m - 2) := by
  set Good : Finset (Fin (pitfallNumVars m)) := Finset.univ \ pitfallVars m
  have hN_eq := pitfallNumVars_eq m
  have hhc_eq := hardCount_eq m
  have hN_pos : 0 < pitfallNumVars m := by nlinarith
  have hr_le : m - 2 ≤ pitfallNumVars m := by
    have : m - 2 ≤ m := Nat.sub_le m 2
    nlinarith
  have hprob_eq :
      uniformProb (fun π₀ : Equiv.Perm (Fin (pitfallNumVars m)) =>
        ∀ j : Fin (hardCount m), m - 2 ≤ (π₀ (pitfallVar m j)).1) =
      uniformProb (fun π : Equiv.Perm (Fin (pitfallNumVars m)) =>
        ∀ i : Fin (pitfallNumVars m), i.1 < m - 2 → π i ∈ Good) := by
    refine uniformProb_congr_equiv
      ⟨Equiv.symm, Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩ fun π₀ => ?_
    simp only [Equiv.coe_fn_mk]
    constructor
    · intro hπ i hi
      simp only [Good, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_pitfallVars_iff]
      rintro ⟨j, hj⟩
      have h1 := hπ j
      have h2 : π₀ (pitfallVar m j) = i := by rw [hj, Equiv.apply_symm_apply]
      rw [h2] at h1
      omega
    · intro hπ j
      by_contra hlt
      push Not at hlt
      have hg := hπ (π₀ (pitfallVar m j)) hlt
      simp only [Good, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_pitfallVars_iff] at hg
      exact hg ⟨j, (Equiv.symm_apply_apply π₀ (pitfallVar m j)).symm⟩
  rw [hprob_eq]
  have hgood_card : Good.card = hardCount m + 2 * m := by
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (pitfallVars m))
    rw [Finset.card_univ, Fintype.card_fin, card_pitfallVars] at h1
    change Good.card = pitfallNumVars m - hardCount m at h1
    omega
  have hratio : (Good.card : ℝ) / (pitfallNumVars m : ℝ) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (pitfallNumVars m : ℝ)) (by norm_num)]
    have hnat : Good.card * 4 ≤ 3 * pitfallNumVars m := by nlinarith
    exact_mod_cast hnat
  calc
    uniformProb (fun π : Equiv.Perm (Fin (pitfallNumVars m)) =>
        ∀ i : Fin (pitfallNumVars m), i.1 < m - 2 → π i ∈ Good)
      ≤ ((Good.card : ℝ) / (pitfallNumVars m : ℝ)) ^ (m - 2) :=
        uniformProb_perm_prefix_mem_le hN_pos Good (m - 2) hr_le
    _ ≤ (3 / 4 : ℝ) ^ (m - 2) := by gcongr

/-- Exact symmetry probability for subset minimization: for any subset `U : Finset (Fin N)` and
`u₀ ∈ U`, the probability that a uniform permutation `π : Equiv.Perm (Fin N)` minimizes `U` at `u₀`
equals `1 / U.card` (and is therefore at least `1 / N`). -/
theorem uniformProb_perm_min_eq {N : ℕ} {U : Finset (Fin N)} {u₀ : Fin N} (hu₀ : u₀ ∈ U) :
    uniformProb (fun π : Equiv.Perm (Fin N) => ∀ u ∈ U, π u₀ ≤ π u) = 1 / (U.card : ℝ) := by
  classical
  let E : Fin N → Finset (Equiv.Perm (Fin N)) := fun u =>
    Finset.univ.filter fun π : Equiv.Perm (Fin N) => ∀ w ∈ U, π u ≤ π w
  have heq_card : ∀ u ∈ U, (E u).card = (E u₀).card := by
    intro u hu
    refine Finset.card_nbij (fun π => π * Equiv.swap u u₀) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro w hw
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.Perm.mul_apply]
      by_cases hwu : w = u
      · subst hwu; rw [Equiv.swap_apply_left]; exact hπ u₀ hu₀
      · by_cases hwu0 : w = u₀
        · subst hwu0; rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hwu hwu0]; exact hπ w hw
    · intro a _ b _ h; exact mul_right_cancel h
    · intro π hπ
      simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨π * Equiv.swap u u₀, ?_, by simp [mul_assoc]⟩
      simp only [Finset.mem_coe, E, Finset.mem_filter, Finset.mem_univ, true_and]
      intro w hw
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.mul_apply]
      by_cases hwu : w = u
      · subst hwu; rw [Equiv.swap_apply_left]
      · by_cases hwu0 : w = u₀
        · subst hwu0; rw [Equiv.swap_apply_right]; exact hπ u hu
        · rw [Equiv.swap_apply_of_ne_of_ne hwu hwu0]; exact hπ w hw
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin N))) = U.biUnion E := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, E, Finset.mem_filter, true_and, true_iff]
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image U (fun w => π w) ⟨u₀, hu₀⟩
    exact ⟨u, hu, hmin⟩
  have hdisj : Set.PairwiseDisjoint (U : Set (Fin N)) E := by
    intro u₁ hu₁ u₂ hu₂ hne
    simp only [Function.onFun, Finset.disjoint_left, E, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro π h1 h2
    exact hne (π.injective (le_antisymm (h1 u₂ hu₂) (h2 u₁ hu₁)))
  have htot : Fintype.card (Equiv.Perm (Fin N)) = U.card * (E u₀).card := by
    rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
    calc
      ∑ u ∈ U, (E u).card = ∑ _u ∈ U, (E u₀).card := Finset.sum_congr rfl heq_card
      _ = U.card * (E u₀).card := by simp
  rw [uniformProb_eq_div]
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by
    have : 0 < U.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
    exact_mod_cast this
  have hCpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by positivity
  have htotR : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = (U.card : ℝ) * ((E u₀).card : ℝ) := by
    exact_mod_cast htot
  rw [div_eq_div_iff (ne_of_gt hCpos) (ne_of_gt hUpos)]
  dsimp only [E] at htotR
  linarith

/-! ### Supermartingale upper bound for `k`-partial and full resets -/

/-- Involution averaging identity on finite product spaces `(Fin T → G)`. -/
private theorem sum_update_eq_card_mul_sum {G : Type*} [Fintype G] {T : ℕ} (i : Fin T)
    (F : (Fin T → G) → ℝ) :
    ∑ σ : Fin T → G, ∑ π : G, F (Function.update σ i π) =
      (Fintype.card G : ℝ) * ∑ σ : Fin T → G, F σ := by
  classical
  let swapCoord : (Fin T → G) × G → (Fin T → G) × G := fun p =>
    (Function.update p.1 i p.2, p.1 i)
  have hinv : Function.LeftInverse swapCoord swapCoord := by
    intro ⟨σ, π⟩
    ext j
    · by_cases hj : j = i
      · subst hj; simp [swapCoord]
      · simp [swapCoord, Function.update_of_ne hj]
    · simp [swapCoord]
  have hprod : ∑ σ : Fin T → G, ∑ π : G, F (Function.update σ i π) =
      ∑ p : (Fin T → G) × G, F p.1 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨swapCoord, swapCoord, hinv, hinv⟩
      (fun p => F (Function.update p.1 i p.2)) (fun p => F p.1) fun _ => rfl
  rw [hprod, Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

/-- Supermartingale potential for `preResetTrace k R₀`:
`Φ_t(σ) = 1_{running at t} * 2^(-S_t) * (1 - 1/(2N))^(-(t - D_t))`. -/
private noncomputable def smPhi (m k T : ℕ) (R₀ : SolverState (pitfallNumVars m)) (t : ℕ)
    (σ : Fin T → Equiv.Perm (Fin (pitfallNumVars m))) : ℝ :=
  match preResetTrace k R₀ (padStream σ) t with
  | none => 0
  | some R =>
    (2 : ℝ) ^ (-(learnedEasySels m R.db).card : ℤ) *
      (1 - 1 / (2 * (pitfallNumVars m : ℝ))) ^
        (-((t - preDepthLeCount k R₀ (padStream σ) t : ℕ) : ℤ))

/-- **Unified exponential-tail upper bound for `k`-partial resets**:
for every `m ≥ 1`, every `k : ℕ`, every initial permutation `π₀`, and every `γ : ℝ`, with budget
`T = (2 * pitfallNumVars m + 1) ^ k + 4 * m * pitfallNumVars m + 1`, the probability over uniform
`σ : Fin T → Equiv.Perm (Fin (pitfallNumVars m))` that `runSolver (.partialReset k) T` fails to
solve `pitfallFormula m` is at most `Real.exp (-m)`. -/
theorem partialReset_failure_prob_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (π₀ : Equiv.Perm (Fin (pitfallNumVars m))) (γ : ℝ) :
    let N := pitfallNumVars m
    let T := (2 * N + 1) ^ k + 4 * m * N + 1
    uniformProb (fun σ : Fin T → Equiv.Perm (Fin N) =>
      ¬ SolvedWithin (.partialReset k) T (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ)) ≤
        Real.exp (-(m : ℝ)) := by
  classical
  dsimp only
  set S₀ := SolverState.init (pitfallFormula m) π₀ γ
  set T_step := (2 * pitfallNumVars m + 1) ^ k + 4 * m * pitfallNumVars m
  have hS0_pref : HasPitfallPrefix m S₀ := hasPitfallPrefix_init m π₀ γ
  have hwin0_spec := hS0_pref.runWindow_spec
  cases hwin0 : runWindow S₀ with
  | sat _ =>
    rw [hwin0] at hwin0_spec
    exact False.elim hwin0_spec
  | unsat _ _ =>
    have hzero : uniformProb (fun σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)) =>
        ¬ SolvedWithin (.partialReset k) (T_step + 1) S₀ (padStream σ)) = 0 := by
      rw [uniformProb_eq_div]
      have hempty : (Finset.univ.filter
          fun σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)) =>
          ¬ SolvedWithin (.partialReset k) (T_step + 1) S₀ (padStream σ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _
        push Not
        refine ⟨0, ?_⟩
        rw [runSolver_eq, runSolverAux_succ, hwin0]
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hzero]
    exact le_of_lt (Real.exp_pos _)
  | conflict R₀ learnt₀ depth₀ =>
    rw [hwin0] at hwin0_spec
    have hR0_pref : HasPitfallPrefix m R₀ := hwin0_spec.1
    have hN_ge : 2 ≤ pitfallNumVars m := by
      have h1 := pitfallNumVars_eq m
      have h2 := hardCount_eq m
      nlinarith
    set q : ℝ := 1 - 1 / (2 * (pitfallNumVars m : ℝ))
    have hN_pos : (0 : ℝ) < (pitfallNumVars m : ℝ) := by positivity
    have hq_pos : 0 < q := by
      dsimp only [q]
      have : (2 : ℝ) ≤ (pitfallNumVars m : ℝ) := by exact_mod_cast hN_ge
      have : 1 / (2 * (pitfallNumVars m : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hq_lt1 : q < 1 := by
      dsimp only [q]
      have : (0 : ℝ) < 1 / (2 * (pitfallNumVars m : ℝ)) := by positivity
      linarith
    have hsm_step : ∀ t, t < T_step + 1 →
        ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
          smPhi m k (T_step + 1) R₀ (t + 1) σ ≤
        ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
          smPhi m k (T_step + 1) R₀ t σ := by
      intro t ht
      have hGpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := by
        positivity
      suffices havg : ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
          ∑ π : Equiv.Perm (Fin (pitfallNumVars m)),
            smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π) ≤
          (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) *
            ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
              smPhi m k (T_step + 1) R₀ t σ by
        rw [sum_update_eq_card_mul_sum ⟨t, ht⟩ (smPhi m k (T_step + 1) R₀ (t + 1))] at havg
        exact le_of_mul_le_mul_left havg hGpos
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      have hcongr_tr : ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
          preResetTrace k R₀ (padStream (Function.update σ ⟨t, ht⟩ π)) t =
            preResetTrace k R₀ (padStream σ) t := by
        intro π
        refine preResetTrace_congr fun j hj => ?_
        rw [padStream_of_lt _ (lt_trans hj ht), padStream_of_lt _ (lt_trans hj ht)]
        have hne : (⟨j, lt_trans hj ht⟩ : Fin (T_step + 1)) ≠ ⟨t, ht⟩ := by
          intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega
        exact Function.update_of_ne hne π σ
      have hcongr_dc : ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
          preDepthLeCount k R₀ (padStream (Function.update σ ⟨t, ht⟩ π)) t =
            preDepthLeCount k R₀ (padStream σ) t := by
        intro π
        refine preDepthLeCount_congr fun j hj => ?_
        rw [padStream_of_lt _ (lt_trans hj ht), padStream_of_lt _ (lt_trans hj ht)]
        have hne : (⟨j, lt_trans hj ht⟩ : Fin (T_step + 1)) ≠ ⟨t, ht⟩ := by
          intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega
        exact Function.update_of_ne hne π σ
      have hpad_t : ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
          padStream (Function.update σ ⟨t, ht⟩ π) t = π := by
        intro π
        rw [padStream_of_lt _ ht, Function.update_self]
      cases htr : preResetTrace k R₀ (padStream σ) t with
      | none =>
        have hzero : ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
            smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π) = 0 := by
          intro π
          unfold smPhi
          rw [preResetTrace_succ, hcongr_tr π, htr]
        have hsum0 : ∑ π : Equiv.Perm (Fin (pitfallNumVars m)),
            smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π) = 0 :=
          Finset.sum_eq_zero fun π _ => hzero π
        rw [hsum0]
        simp [smPhi, htr]
      | some R =>
        have hR_pref : HasPitfallPrefix m R := preResetTrace_hasPitfallPrefix hR0_pref _ t htr
        set s : ℕ := (learnedEasySels m R.db).card
        set d : ℕ := preDepthLeCount k R₀ (padStream σ) t
        have hd_le : d ≤ t := preDepthLeCount_le_step k R₀ (padStream σ) t
        have hphi_t : smPhi m k (T_step + 1) R₀ t σ =
            (2 : ℝ) ^ (-(s : ℤ)) * q ^ (-((t - d : ℕ) : ℤ)) := by
          unfold smPhi
          rw [htr]
        have hphi_t_nn : 0 ≤ smPhi m k (T_step + 1) R₀ t σ := by rw [hphi_t]; positivity
        rcases partialReset_window_progress hm k hR_pref with hlow | ⟨i_star, U, _, hi_U, hgood⟩
        · have hpt : ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
              smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π) ≤
                smPhi m k (T_step + 1) R₀ t σ := by
            intro π
            have hL := hlow π
            rw [hphi_t]
            unfold smPhi
            rw [preResetTrace_succ, preDepthLeCount_succ, hcongr_tr π, hcongr_dc π, hpad_t π, htr]
            dsimp only
            cases hwin : runWindow (applyPartialReset k R π) with
            | sat _ => rw [hwin] at hL; exact False.elim hL
            | unsat _ _ => positivity
            | conflict R' learnt' depth' =>
              rw [hwin] at hL
              dsimp only
              simp only [hL.1, ↓reduceIte]
              have hsub_eq : t + 1 - (d + 1) = t - d := by omega
              rw [hsub_eq]
              have hs_le : s ≤ (learnedEasySels m R'.db).card := by
                rw [hL.2]
                exact Finset.card_le_card (learnedEasySels_subset_append m R.db learnt')
              have hpow_le : (2 : ℝ) ^ (-((learnedEasySels m R'.db).card : ℤ)) ≤
                  (2 : ℝ) ^ (-(s : ℤ)) := by
                rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
                exact inv_anti₀ (by positivity)
                  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs_le)
              exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
          calc
            ∑ π : Equiv.Perm (Fin (pitfallNumVars m)),
                smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π)
              ≤ ∑ _π : Equiv.Perm (Fin (pitfallNumVars m)), smPhi m k (T_step + 1) R₀ t σ :=
                Finset.sum_le_sum fun π _ => hpt π
            _ = (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) *
                  smPhi m k (T_step + 1) R₀ t σ := by
                simp [Finset.sum_const, nsmul_eq_mul]
        · set GoodPerm : Finset (Equiv.Perm (Fin (pitfallNumVars m))) :=
            Finset.univ.filter fun π : Equiv.Perm (Fin (pitfallNumVars m)) =>
              ∀ u ∈ U, π (easySelVar m i_star) ≤ π u
          have hq_inv_step : ∀ d', d' ≤ 1 →
              q ^ (-((t + 1 - (d + d') : ℕ) : ℤ)) ≤ q⁻¹ * q ^ (-((t - d : ℕ) : ℤ)) := by
            intro d' hd'
            have hle : t + 1 - (d + d') ≤ (t - d) + 1 := by omega
            have hpow_ge : q ^ ((t - d) + 1) ≤ q ^ (t + 1 - (d + d')) :=
              pow_le_pow_of_le_one (le_of_lt hq_pos) (le_of_lt hq_lt1) hle
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            calc
              (q ^ (t + 1 - (d + d')))⁻¹ ≤ (q ^ ((t - d) + 1))⁻¹ :=
                inv_anti₀ (by positivity) hpow_ge
              _ = q⁻¹ * (q ^ (t - d))⁻¹ := by rw [pow_succ', mul_inv]
          have hbound_all : ∀ π : Equiv.Perm (Fin (pitfallNumVars m)),
              smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π) ≤
                q⁻¹ * smPhi m k (T_step + 1) R₀ t σ := by
            intro π
            have hsp := (hR_pref.applyPartialReset k π).runWindow_spec
            rw [hphi_t]
            unfold smPhi
            rw [preResetTrace_succ, preDepthLeCount_succ, hcongr_tr π, hcongr_dc π, hpad_t π, htr]
            dsimp only
            cases hwin : runWindow (applyPartialReset k R π) with
            | sat _ => rw [hwin] at hsp; exact False.elim hsp
            | unsat _ _ => positivity
            | conflict R' learnt' depth' =>
              rw [hwin] at hsp
              dsimp only
              have hs_le : s ≤ (learnedEasySels m R'.db).card := by
                rw [hsp.2, applyPartialReset_db]
                exact Finset.card_le_card (learnedEasySels_subset_append m R.db learnt')
              have h2 : (2 : ℝ) ^ (-((learnedEasySels m R'.db).card : ℤ)) ≤
                  (2 : ℝ) ^ (-(s : ℤ)) := by
                rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
                exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hs_le)
              have hq1 : q ^ (-((t + 1 - (d + if depth' ≤ k then 1 else 0) : ℕ) : ℤ)) ≤
                  q⁻¹ * q ^ (-((t - d : ℕ) : ℤ)) := hq_inv_step _ (by split_ifs <;> omega)
              calc
                (2 : ℝ) ^ (-((learnedEasySels m R'.db).card : ℤ)) *
                    q ^ (-((t + 1 - (d + if depth' ≤ k then 1 else 0) : ℕ) : ℤ))
                  ≤ (2 : ℝ) ^ (-(s : ℤ)) * (q⁻¹ * q ^ (-((t - d : ℕ) : ℤ))) :=
                    mul_le_mul h2 hq1 (by positivity) (by positivity)
                _ = q⁻¹ * ((2 : ℝ) ^ (-(s : ℤ)) * q ^ (-((t - d : ℕ) : ℤ))) := by ring
          have hbound_good : ∀ π ∈ GoodPerm,
              smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π) ≤
                (1 / 2 : ℝ) * q⁻¹ * smPhi m k (T_step + 1) R₀ t σ := by
            intro π hπ
            simp only [GoodPerm, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
            have hg := hgood π hπ
            rw [hphi_t]
            unfold smPhi
            rw [preResetTrace_succ, preDepthLeCount_succ, hcongr_tr π, hcongr_dc π, hpad_t π, htr]
            dsimp only
            cases hwin : runWindow (applyPartialReset k R π) with
            | sat _ => rw [hwin] at hg; exact False.elim hg
            | unsat _ _ => positivity
            | conflict R' learnt' depth' =>
              rw [hwin] at hg
              dsimp only
              have h2eq : (2 : ℝ) ^ (-((learnedEasySels m R'.db).card : ℤ)) =
                  (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) := by
                rw [hg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ', mul_inv]
                ring
              have hq1 : q ^ (-((t + 1 - (d + if depth' ≤ k then 1 else 0) : ℕ) : ℤ)) ≤
                  q⁻¹ * q ^ (-((t - d : ℕ) : ℤ)) := hq_inv_step _ (by split_ifs <;> omega)
              rw [h2eq]
              calc
                ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(s : ℤ))) *
                    q ^ (-((t + 1 - (d + if depth' ≤ k then 1 else 0) : ℕ) : ℤ))
                  ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(s : ℤ))) * (q⁻¹ * q ^ (-((t - d : ℕ) : ℤ))) :=
                    mul_le_mul_of_nonneg_left hq1 (by positivity)
                _ = (1 / 2 : ℝ) * q⁻¹ * ((2 : ℝ) ^ (-(s : ℤ)) * q ^ (-((t - d : ℕ) : ℤ))) := by
                    ring
          have hsplit :
              ∑ π : Equiv.Perm (Fin (pitfallNumVars m)),
                  smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π) =
                (∑ π ∈ GoodPerm,
                  smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π)) +
                (∑ π ∈ Finset.univ \ GoodPerm,
                  smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π)) := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
              (Finset.subset_univ GoodPerm)]
          have hprob_good : (1 : ℝ) / (pitfallNumVars m : ℝ) ≤
              (GoodPerm.card : ℝ) / (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := by
            have heq := uniformProb_perm_min_eq hi_U
            rw [uniformProb_eq_div] at heq
            have hUle : (U.card : ℝ) ≤ (pitfallNumVars m : ℝ) := by
              have := Finset.card_le_univ U
              rw [Fintype.card_fin] at this
              exact_mod_cast this
            have hUpos : (0 : ℝ) < (U.card : ℝ) := by
              have := Finset.card_pos.mpr ⟨easySelVar m i_star, hi_U⟩
              exact_mod_cast this
            have hge : (1 : ℝ) / (pitfallNumVars m : ℝ) ≤ 1 / (U.card : ℝ) :=
              one_div_le_one_div_of_le hUpos hUle
            exact le_trans hge (le_of_eq heq.symm)
          have hsdiff_card : ((Finset.univ \ GoodPerm).card : ℝ) =
              (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) - (GoodPerm.card : ℝ) := by
            have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ GoodPerm)
            have h2 : GoodPerm.card ≤ Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) :=
              Finset.card_le_univ _
            rw [Finset.card_univ] at h1
            have hnat : (Finset.univ \ GoodPerm).card + GoodPerm.card =
                Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) := by omega
            have hreal : ((Finset.univ \ GoodPerm).card : ℝ) + (GoodPerm.card : ℝ) =
                (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := by exact_mod_cast hnat
            linarith
          have hfactor :
              (GoodPerm.card : ℝ) * ((1 / 2 : ℝ) * q⁻¹) +
                ((Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) - (GoodPerm.card : ℝ)) *
                  q⁻¹ ≤
                (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := by
            have hgp : (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) /
                (pitfallNumVars m : ℝ) ≤ (GoodPerm.card : ℝ) := by
              rw [le_div_iff₀ hGpos] at hprob_good
              linarith [show (1 : ℝ) / (pitfallNumVars m : ℝ) *
                  (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) =
                (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) /
                  (pitfallNumVars m : ℝ) by ring]
            have h1 : (GoodPerm.card : ℝ) * ((1 / 2 : ℝ) * q⁻¹) +
                ((Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) - (GoodPerm.card : ℝ)) *
                  q⁻¹ =
                ((Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) -
                  (GoodPerm.card : ℝ) / 2) * q⁻¹ := by ring
            rw [h1, mul_inv_le_iff₀ hq_pos]
            have h2 : (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) * q =
                (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) -
                  ((Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) /
                    (pitfallNumVars m : ℝ)) / 2 := by
              dsimp only [q]; ring
            linarith
          calc
            ∑ π : Equiv.Perm (Fin (pitfallNumVars m)),
                smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π)
              = (∑ π ∈ GoodPerm,
                  smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π)) +
                (∑ π ∈ Finset.univ \ GoodPerm,
                  smPhi m k (T_step + 1) R₀ (t + 1) (Function.update σ ⟨t, ht⟩ π)) := hsplit
            _ ≤ (∑ _π ∈ GoodPerm, (1 / 2 : ℝ) * q⁻¹ * smPhi m k (T_step + 1) R₀ t σ) +
                (∑ _π ∈ Finset.univ \ GoodPerm, q⁻¹ * smPhi m k (T_step + 1) R₀ t σ) :=
                add_le_add (Finset.sum_le_sum hbound_good)
                  (Finset.sum_le_sum fun π _ => hbound_all π)
            _ = ((GoodPerm.card : ℝ) * ((1 / 2 : ℝ) * q⁻¹) +
                  ((Finset.univ \ GoodPerm).card : ℝ) * q⁻¹) * smPhi m k (T_step + 1) R₀ t σ := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ = ((GoodPerm.card : ℝ) * ((1 / 2 : ℝ) * q⁻¹) +
                  ((Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) - (GoodPerm.card : ℝ)) *
                    q⁻¹) * smPhi m k (T_step + 1) R₀ t σ := by rw [hsdiff_card]
            _ ≤ (Fintype.card (Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) *
                  smPhi m k (T_step + 1) R₀ t σ :=
                mul_le_mul_of_nonneg_right hfactor hphi_t_nn
    have hsm_T : ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
        smPhi m k (T_step + 1) R₀ T_step σ ≤
        (Fintype.card (Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := by
      have hind : ∀ t ≤ T_step,
          ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
            smPhi m k (T_step + 1) R₀ t σ ≤
          ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
            smPhi m k (T_step + 1) R₀ 0 σ := by
        intro t
        induction t with
        | zero => intro _; exact le_rfl
        | succ t ih =>
          intro ht
          exact le_trans (hsm_step t (by omega)) (ih (by omega))
      have h0 : ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
          smPhi m k (T_step + 1) R₀ 0 σ ≤
          (Fintype.card (Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := by
        calc
          ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
              smPhi m k (T_step + 1) R₀ 0 σ
            ≤ ∑ _σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)), (1 : ℝ) := by
              refine Finset.sum_le_sum fun σ _ => ?_
              simp only [smPhi, preResetTrace_zero, preDepthLeCount_zero, Nat.sub_zero,
                Nat.cast_zero, neg_zero, zpow_zero, mul_one, zpow_neg, zpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          _ = (Fintype.card (Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := by
              simp
      exact le_trans (hind T_step le_rfl) h0
    set Fail : Finset (Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m))) :=
      Finset.univ.filter fun σ =>
        ¬ SolvedWithin (.partialReset k) (T_step + 1) S₀ (padStream σ)
    have hfail_lower : ∀ σ ∈ Fail,
        (2 : ℝ) ^ (-(m : ℤ)) * q ^ (-((4 * m * pitfallNumVars m : ℕ) : ℤ)) ≤
          smPhi m k (T_step + 1) R₀ T_step σ := by
      intro σ hσ
      simp only [Fail, Finset.mem_filter, Finset.mem_univ, true_and, solvedWithin_iff] at hσ
      have htimeout : ∃ S_f,
          runSolver (.partialReset k) (T_step + 1) S₀ (padStream σ) = .timeout S_f := by
        cases hres : runSolver (.partialReset k) (T_step + 1) S₀ (padStream σ) with
        | unsat c => exact absurd ⟨c, hres⟩ hσ
        | sat M =>
          exfalso
          exact pitfallFormula_not_satisfiable m (runSolver_sat_satisfiable hres)
        | timeout S_f => exact ⟨S_f, rfl⟩
      rw [runSolver_eq, runSolverAux_is_timeout_iff] at htimeout
      simp only [zero_add] at htimeout
      rw [solverTrace_eq_preResetTrace_map hwin0] at htimeout
      cases htr : preResetTrace k R₀ (padStream σ) T_step with
      | none => rw [htr] at htimeout; simp at htimeout
      | some R =>
        unfold smPhi
        rw [htr]
        have hs_le : (learnedEasySels m R.db).card ≤ m := card_learnedEasySels_le m R.db
        have h2 : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-((learnedEasySels m R.db).card : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hs_le)
        have hd_le : preDepthLeCount k R₀ (padStream σ) T_step ≤ (2 * pitfallNumVars m + 1) ^ k :=
          preDepthLeCount_le hwin0 (padStream σ) T_step
        have hsub_ge : 4 * m * pitfallNumVars m ≤
            T_step - preDepthLeCount k R₀ (padStream σ) T_step := by
          dsimp only [T_step] at hd_le ⊢
          omega
        have hq_le : q ^ (-((4 * m * pitfallNumVars m : ℕ) : ℤ)) ≤
            q ^ (-((T_step - preDepthLeCount k R₀ (padStream σ) T_step : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity)
            (pow_le_pow_of_le_one (le_of_lt hq_pos) (le_of_lt hq_lt1) hsub_ge)
        exact mul_le_mul h2 hq_le (by positivity) (by positivity)
    have hsm_nn : ∀ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
        0 ≤ smPhi m k (T_step + 1) R₀ T_step σ := by
      intro σ; unfold smPhi; cases preResetTrace k R₀ (padStream σ) T_step <;> positivity
    have hmarkov : (Fail.card : ℝ) *
        ((2 : ℝ) ^ (-(m : ℤ)) * q ^ (-((4 * m * pitfallNumVars m : ℕ) : ℤ))) ≤
        (Fintype.card (Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := by
      calc
        (Fail.card : ℝ) * ((2 : ℝ) ^ (-(m : ℤ)) * q ^ (-((4 * m * pitfallNumVars m : ℕ) : ℤ)))
          = ∑ _σ ∈ Fail, (2 : ℝ) ^ (-(m : ℤ)) * q ^ (-((4 * m * pitfallNumVars m : ℕ) : ℤ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ Fail, smPhi m k (T_step + 1) R₀ T_step σ := Finset.sum_le_sum hfail_lower
        _ ≤ ∑ σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)),
              smPhi m k (T_step + 1) R₀ T_step σ :=
            Finset.sum_le_univ_sum_of_nonneg hsm_nn
        _ ≤ (Fintype.card (Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := hsm_T
    have hprob_le : uniformProb (fun σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)) =>
        ¬ SolvedWithin (.partialReset k) (T_step + 1) S₀ (padStream σ)) ≤
        (2 : ℝ) ^ m * q ^ (4 * m * pitfallNumVars m) := by
      rw [uniformProb_eq_div]
      have htot_pos : (0 : ℝ) <
          (Fintype.card (Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m))) : ℝ) := by
        positivity
      rw [div_le_iff₀ htot_pos]
      have hinv : (2 : ℝ) ^ (-(m : ℤ)) * q ^ (-((4 * m * pitfallNumVars m : ℕ) : ℤ)) =
          ((2 : ℝ) ^ m * q ^ (4 * m * pitfallNumVars m))⁻¹ := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_inv]
      rw [hinv] at hmarkov
      have hpos_rhs : (0 : ℝ) < (2 : ℝ) ^ m * q ^ (4 * m * pitfallNumVars m) := by positivity
      rwa [mul_inv_le_iff₀ hpos_rhs, mul_comm] at hmarkov
    have hq_exp : q ≤ Real.exp (-(1 / (2 * (pitfallNumVars m : ℝ)))) := by
      have := Real.add_one_le_exp (-(1 / (2 * (pitfallNumVars m : ℝ))))
      dsimp only [q]
      linarith
    have hq_pow : q ^ (4 * m * pitfallNumVars m) ≤ Real.exp (-(2 * (m : ℝ))) := by
      calc
        q ^ (4 * m * pitfallNumVars m)
          ≤ (Real.exp (-(1 / (2 * (pitfallNumVars m : ℝ))))) ^ (4 * m * pitfallNumVars m) :=
            pow_le_pow_left₀ (le_of_lt hq_pos) hq_exp _
        _ = Real.exp (((4 * m * pitfallNumVars m : ℕ) : ℝ) *
              (-(1 / (2 * (pitfallNumVars m : ℝ))))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-(2 * (m : ℝ))) := by
            congr 1
            push_cast
            field_simp
            ring
    have h2_pow : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc
        (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2e m
        _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    calc
      uniformProb (fun σ : Fin (T_step + 1) → Equiv.Perm (Fin (pitfallNumVars m)) =>
          ¬ SolvedWithin (.partialReset k) (T_step + 1) S₀ (padStream σ))
        ≤ (2 : ℝ) ^ m * q ^ (4 * m * pitfallNumVars m) := hprob_le
      _ ≤ Real.exp (m : ℝ) * Real.exp (-(2 * (m : ℝ))) :=
          mul_le_mul h2_pow hq_pow (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-! ### Budget monotonicity, conflict-count bound, and polynomial-vs-exponential threshold -/

private theorem runSolverAux_congr {N : ℕ} (pol : ResetPolicy) (S : SolverState N)
    {πs₁ πs₂ : ℕ → Equiv.Perm (Fin N)} {rem el : ℕ}
    (h : ∀ j, el ≤ j → j < el + rem → πs₁ j = πs₂ j) :
    runSolverAux pol πs₁ rem el S = runSolverAux pol πs₂ rem el S := by
  induction rem generalizing el S with
  | zero => rw [runSolverAux_zero, runSolverAux_zero]
  | succ rem ih =>
    rw [runSolverAux_succ, runSolverAux_succ]
    cases runWindow S with
    | unsat _ _ => rfl
    | sat _ => rfl
    | conflict S' _ _ =>
      dsimp only
      rw [h el le_rfl (by omega)]
      exact ih _ (el := el + 1) fun j hj1 hj2 => h j (by omega) (by omega)

private theorem solvedWithin_mono_budget {N : ℕ} {pol : ResetPolicy} {S : SolverState N}
    {πs : ℕ → Equiv.Perm (Fin N)} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hsol : SolvedWithin pol t₁ S πs) : SolvedWithin pol t₂ S πs := by
  rcases hsol with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [runSolver_eq] at hc ⊢
  have haux : ∀ (r₁ r₂ el : ℕ) (S' : SolverState N),
      r₁ ≤ r₂ → runSolverAux pol πs r₁ el S' = .unsat c →
        runSolverAux pol πs r₂ el S' = .unsat c := by
    intro r₁
    induction r₁ with
    | zero => intro _ _ _ _ h0; rw [runSolverAux_zero] at h0; simp at h0
    | succ r₁ ih =>
      intro r₂ el S' hle' h1
      obtain ⟨r₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r₂ ≠ 0)
      rw [runSolverAux_succ] at h1 ⊢
      cases hwin : runWindow S' with
      | sat _ => rw [hwin] at h1; simp at h1
      | unsat _ _ => rw [hwin] at h1; exact h1
      | conflict S'' _ _ =>
        rw [hwin] at h1
        exact ih r₂' (el + 1) _ (by omega) h1
  exact haux t₁ t₂ 0 S hle hc

/-- Increasing the stream length `T₀ ≤ T` can only increase the uniform probability of solving
within budget. -/
private theorem uniformProb_solvedWithin_mono_budget {N : ℕ} (pol : ResetPolicy)
    (S₀ : SolverState N) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    uniformProb (fun σ₀ : Fin T₀ → Equiv.Perm (Fin N) =>
      SolvedWithin pol T₀ S₀ (padStream σ₀)) ≤
    uniformProb (fun σ : Fin T → Equiv.Perm (Fin N) =>
      SolvedWithin pol T S₀ (padStream σ)) := by
  let res : (Fin T → Equiv.Perm (Fin N)) ≃
      (Fin T₀ → Equiv.Perm (Fin N)) × (Fin (T - T₀) → Equiv.Perm (Fin N)) :=
    { toFun := fun σ => (fun i => σ ⟨i.1, lt_of_lt_of_le i.2 hT⟩,
        fun j => σ ⟨T₀ + j.1, by omega⟩)
      invFun := fun p i =>
        if h : i.1 < T₀ then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - T₀, by omega⟩
      left_inv := fun σ => by
        funext i
        by_cases h : i.1 < T₀
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      right_inv := fun ⟨p₁, p₂⟩ => Prod.ext
        (funext fun i => by simp [i.2])
        (funext fun i => by
          have hnot : ¬ (T₀ + i.1 < T₀) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)) }
  have heq : uniformProb (fun σ : Fin T → Equiv.Perm (Fin N) =>
      SolvedWithin pol T₀ S₀ (padStream σ)) =
      uniformProb (fun σ₀ : Fin T₀ → Equiv.Perm (Fin N) =>
        SolvedWithin pol T₀ S₀ (padStream σ₀)) := by
    calc
      uniformProb (fun σ : Fin T → Equiv.Perm (Fin N) => SolvedWithin pol T₀ S₀ (padStream σ))
        = uniformProb (fun p : (Fin T₀ → Equiv.Perm (Fin N)) ×
            (Fin (T - T₀) → Equiv.Perm (Fin N)) => SolvedWithin pol T₀ S₀ (padStream p.1)) := by
          refine uniformProb_congr_equiv res fun σ => ?_
          have hrun := runSolverAux_congr pol S₀ (πs₁ := padStream σ) (πs₂ := padStream (res σ).1)
            (rem := T₀) (el := 0) fun j _ hj => by
              have hj' : j < T₀ := by omega
              rw [padStream_of_lt _ (lt_of_lt_of_le hj' hT), padStream_of_lt _ hj']; rfl
          simp only [solvedWithin_iff, runSolver_eq, hrun]
      _ = uniformProb (fun σ₀ : Fin T₀ → Equiv.Perm (Fin N) =>
            SolvedWithin pol T₀ S₀ (padStream σ₀)) :=
          uniformProb_fst_eq (α := Fin T₀ → Equiv.Perm (Fin N))
            (β := Fin (T - T₀) → Equiv.Perm (Fin N))
            (fun σ₀ => SolvedWithin pol T₀ S₀ (padStream σ₀))
  rw [← heq]
  exact uniformProb_mono fun σ h => solvedWithin_mono_budget hT h

private theorem runSolverAux_unsat_le {N : ℕ} {pol : ResetPolicy}
    {πs : ℕ → Equiv.Perm (Fin N)} {rem elapsed c : ℕ} {S : SolverState N}
    (h : runSolverAux pol πs rem elapsed S = .unsat c) : c < elapsed + rem := by
  induction rem generalizing elapsed S with
  | zero => rw [runSolverAux_zero] at h; simp at h
  | succ rem ih =>
    rw [runSolverAux_succ] at h
    cases hwin : runWindow S with
    | sat _ => rw [hwin] at h; simp at h
    | unsat _ _ =>
      rw [hwin] at h
      simp only [SolverResult.unsat.injEq] at h
      omega
    | conflict S' _ _ =>
      rw [hwin] at h
      have := ih h
      omega

private theorem runSolver_unsat_lt {N : ℕ} {pol : ResetPolicy} {T c : ℕ} {S₀ : SolverState N}
    {πs : ℕ → Equiv.Perm (Fin N)} (h : runSolver pol T S₀ πs = .unsat c) : c < T := by
  rw [runSolver_eq] at h
  have := runSolverAux_unsat_le h
  omega

/-- Elementary constructive separation: for any constants `A d : ℕ`, there exists `m₀` such that
`A * (m + 1) ^ d < 2 ^ (m / 24)` for all `m ≥ m₀`. -/
private theorem exists_poly_lt_two_pow_div24 (A d : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, A * (m + 1) ^ d < 2 ^ (m / 24) := by
  have hpow_le : ∀ q : ℕ, q + 1 ≤ 2 ^ q := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [pow_succ']
      omega
  have hnd : ∀ n : ℕ, n ^ (d + 1) ≤ (d + 1) ^ (d + 1) * 2 ^ n := by
    intro n
    set q := n / (d + 1)
    have hq_lt : n ≤ (d + 1) * (q + 1) := by
      have h1 := Nat.lt_mul_div_succ n (Nat.succ_pos d)
      rw [Nat.succ_eq_add_one] at h1
      dsimp only [q]
      omega
    have hq_mul : q * (d + 1) ≤ n := by
      rw [mul_comm]; exact Nat.mul_div_le n (d + 1)
    calc
      n ^ (d + 1)
        ≤ ((d + 1) * (q + 1)) ^ (d + 1) := Nat.pow_le_pow_left hq_lt (d + 1)
      _ = (d + 1) ^ (d + 1) * (q + 1) ^ (d + 1) := mul_pow _ _ _
      _ ≤ (d + 1) ^ (d + 1) * (2 ^ q) ^ (d + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hpow_le q) _)
      _ = (d + 1) ^ (d + 1) * 2 ^ (q * (d + 1)) := by rw [← pow_mul]
      _ ≤ (d + 1) ^ (d + 1) * 2 ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq_mul)
  refine ⟨24 * (A * 72 ^ d * (d + 1) ^ (d + 1) + 1), ?_⟩
  intro m hm
  set n := m / 24
  have hn_ge : A * 72 ^ d * (d + 1) ^ (d + 1) + 1 ≤ n := by
    dsimp only [n]
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 24)).mpr (by linarith)
  have hn_pos : 1 ≤ n := by omega
  have hm_le : m + 1 ≤ 72 * n := by
    have hdiv : m < 24 * (n + 1) := by
      have := Nat.lt_mul_div_succ m (by norm_num : 0 < 24)
      dsimp only [n]
      omega
    omega
  have h1 : A * (m + 1) ^ d * (d + 1) ^ (d + 1) < (d + 1) ^ (d + 1) * 2 ^ n := by
    calc
      A * (m + 1) ^ d * (d + 1) ^ (d + 1)
        ≤ A * (72 * n) ^ d * (d + 1) ^ (d + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_le d))
      _ = (A * 72 ^ d * (d + 1) ^ (d + 1)) * n ^ d := by rw [mul_pow]; ring
      _ < n * n ^ d := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hn_pos)
      _ = n ^ (d + 1) := by rw [pow_succ']
      _ ≤ (d + 1) ^ (d + 1) * 2 ^ n := hnd n
  rw [mul_comm ((d + 1) ^ (d + 1)) (2 ^ n)] at h1
  exact Nat.lt_of_mul_lt_mul_right h1

/-- Any polynomial conflict budget `C * (pitfallNumVars m) ^ d` eventually satisfies the
sub-exponential threshold `(pitfallFormula m).length + (T + 1) * pitfallNumVars m < 2 ^ (m / 24)`.
-/
theorem exists_threshold_poly_lt_pitfall_lower (C d : ℕ) :
    ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m ≥ m₀,
      (pitfallFormula m).length +
        (C * (pitfallNumVars m) ^ d + 1) * pitfallNumVars m < 2 ^ (m / 24) := by
  obtain ⟨m₁, hm₁⟩ := exists_poly_lt_two_pow_div24 (15 + (C + 1) * 4 ^ (d + 1)) (2 * d + 4)
  refine ⟨max 4 m₁, le_max_left _ _, ?_⟩
  intro m hm
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
  have hN_le : pitfallNumVars m ≤ 4 * (m + 1) ^ 2 := by
    have h1 := pitfallNumVars_eq m
    have h2 := hardCount_eq m
    nlinarith
  have hlen_le : (pitfallFormula m).length ≤ 15 * (m + 1) ^ 4 := by
    have h := pitfallFormula_length_le m
    have h3 : m ^ 3 ≤ (m + 1) ^ 4 := by nlinarith
    have h2 : m ^ 2 ≤ (m + 1) ^ 4 := by nlinarith
    have h1 : m ≤ (m + 1) ^ 4 := by nlinarith
    have h0 : 1 ≤ (m + 1) ^ 4 := by nlinarith
    nlinarith
  have hpowN : (pitfallNumVars m) ^ d ≤ 4 ^ d * (m + 1) ^ (2 * d) := by
    calc
      (pitfallNumVars m) ^ d
        ≤ (4 * (m + 1) ^ 2) ^ d := Nat.pow_le_pow_left hN_le d
      _ = 4 ^ d * ((m + 1) ^ 2) ^ d := mul_pow _ _ _
      _ = 4 ^ d * (m + 1) ^ (2 * d) := by rw [← pow_mul]
  have hterm2 : (C * (pitfallNumVars m) ^ d + 1) * pitfallNumVars m ≤
      (C + 1) * 4 ^ (d + 1) * (m + 1) ^ (2 * d + 4) := by
    have h1 : C * (pitfallNumVars m) ^ d + 1 ≤ (C + 1) * 4 ^ d * (m + 1) ^ (2 * d) := by
      have hpos : 1 ≤ 4 ^ d * (m + 1) ^ (2 * d) :=
        Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by omega))
      calc
        C * (pitfallNumVars m) ^ d + 1
          ≤ C * (4 ^ d * (m + 1) ^ (2 * d)) + 4 ^ d * (m + 1) ^ (2 * d) :=
            Nat.add_le_add (Nat.mul_le_mul_left C hpowN) hpos
        _ = (C + 1) * 4 ^ d * (m + 1) ^ (2 * d) := by ring
    calc
      (C * (pitfallNumVars m) ^ d + 1) * pitfallNumVars m
        ≤ ((C + 1) * 4 ^ d * (m + 1) ^ (2 * d)) * (4 * (m + 1) ^ 2) :=
          Nat.mul_le_mul h1 hN_le
      _ = (C + 1) * 4 ^ (d + 1) * (m + 1) ^ (2 * d + 2) := by
          rw [pow_succ, pow_add]; ring
      _ ≤ (C + 1) * 4 ^ (d + 1) * (m + 1) ^ (2 * d + 4) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hlen_le' : (pitfallFormula m).length ≤ 15 * (m + 1) ^ (2 * d + 4) :=
    le_trans hlen_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  calc
    (pitfallFormula m).length + (C * (pitfallNumVars m) ^ d + 1) * pitfallNumVars m
      ≤ 15 * (m + 1) ^ (2 * d + 4) + (C + 1) * 4 ^ (d + 1) * (m + 1) ^ (2 * d + 4) :=
        Nat.add_le_add hlen_le' hterm2
    _ = (15 + (C + 1) * 4 ^ (d + 1)) * (m + 1) ^ (2 * d + 4) := by ring
    _ < 2 ^ (m / 24) := hm₁ m hm1

/-! ### Headline Section 4.1 Theorems, Observations, and Corollaries -/

/-- **Theorem (`thm:vinyals20hard`, `main.tex:234-236` — Vinyals' Theorem)**:
for every `m ≥ 4`:
1. `pitfallFormula m` has `N = 2 * m * (m + 1) + 2 * m` variables, at most
   `m ^ 4 + 3 * m ^ 3 + 4 * m ^ 2 + 5 * m + 2` clauses, and a linear-size `4 * m + 1` resolution
   refutation;
2. yet for any VSIDS decay `γ ∈ (0, 1]`, any reset stream `πs`, and any window budget `T` with
   `(pitfallFormula m).length + T * pitfallNumVars m < 2 ^ (m / 24)`, CDCL+VSIDS+restarts solves
   `pitfallFormula m` within `T` conflicts with probability at most `(3 / 4) ^ (m - 2)`. -/
theorem vinyals_theorem {m : ℕ} (hm : 4 ≤ m) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {T : ℕ} (hT : (pitfallFormula m).length + T * pitfallNumVars m < 2 ^ (m / 24))
    (πs : ℕ → Equiv.Perm (Fin (pitfallNumVars m))) :
    (pitfallFormula m).RefutableInSize (4 * m + 1) ∧
    (pitfallFormula m).length ≤ m ^ 4 + 3 * m ^ 3 + 4 * m ^ 2 + 5 * m + 2 ∧
    uniformProb (fun π₀ : Equiv.Perm (Fin (pitfallNumVars m)) =>
      SolvedWithin .restart T (SolverState.init (pitfallFormula m) π₀ γ) πs) ≤
        (3 / 4 : ℝ) ^ (m - 2) := by
  refine ⟨pitfallFormula_refutableInSize m, pitfallFormula_length_le m, ?_⟩
  refine le_trans (uniformProb_mono fun π₀ hsol => ?_) (uniformProb_no_pitfall_in_prefix_le hm)
  intro j
  by_contra hlt
  push Not at hlt
  rcases hsol with ⟨c, hres⟩
  have hclt : c < T := runSolver_unsat_lt hres
  have hlb := pitfall_lower_bound_of_prefix_trigger hm (Or.inl rfl) hγ0 hγ1 ⟨j, hlt⟩ hres
  have hmul : (c + 1) * pitfallNumVars m ≤ T * pitfallNumVars m :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Observation (`obs:partial_upper`, `main.tex:255-257`, `O(1)`-partial resets)**:
for any constant `C : ℕ`, any `m ≥ 1`, any `k ≤ C`, any `γ : ℝ`, and any initial permutation `π₀`,
CDCL+VSIDS+`k`-partial resets solves `pitfallFormula m` within polynomial budget
`T = (2 * N + 1) ^ C + 4 * m * N + 1` conflicts with probability at least `1 - Real.exp (-m)`. -/
theorem observation_partialReset_upper_const {C m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ C) (γ : ℝ)
    (π₀ : Equiv.Perm (Fin (pitfallNumVars m))) :
    let N := pitfallNumVars m
    let T := (2 * N + 1) ^ C + 4 * m * N + 1
    1 - Real.exp (-(m : ℝ)) ≤
      uniformProb (fun σ : Fin T → Equiv.Perm (Fin N) =>
        SolvedWithin (.partialReset k) T
          (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ)) := by
  dsimp only
  set T₀ := (2 * pitfallNumVars m + 1) ^ k + 4 * m * pitfallNumVars m + 1
  set T := (2 * pitfallNumVars m + 1) ^ C + 4 * m * pitfallNumVars m + 1
  have hT_le : T₀ ≤ T := by
    have : (2 * pitfallNumVars m + 1) ^ k ≤ (2 * pitfallNumVars m + 1) ^ C :=
      Nat.pow_le_pow_right (by omega) hk
    dsimp only [T₀, T]
    omega
  have hfail0 := partialReset_failure_prob_le hm k π₀ γ
  have hcomp0 := uniformProb_not (fun σ₀ : Fin T₀ → Equiv.Perm (Fin (pitfallNumVars m)) =>
    SolvedWithin (.partialReset k) T₀ (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ₀))
  have hsol0 : 1 - Real.exp (-(m : ℝ)) ≤
      uniformProb (fun σ₀ : Fin T₀ → Equiv.Perm (Fin (pitfallNumVars m)) =>
        SolvedWithin (.partialReset k) T₀ (SolverState.init (pitfallFormula m) π₀ γ)
          (padStream σ₀)) := by
    dsimp only at hfail0
    linarith
  exact le_trans hsol0 (uniformProb_solvedWithin_mono_budget (.partialReset k) _ hT_le)

/-- **Theorem (`thm:li`, `main.tex:242-244` — Li et al.'s Theorem)**:
for every `m ≥ 1`, every decay `γ : ℝ`, and every initial tie-breaking permutation `π₀`,
CDCL+VSIDS+full resets solves `pitfallFormula m` within polynomial budget
`T = 4 * m * pitfallNumVars m + 2` conflicts with probability at least `1 - Real.exp (-m)`. -/
theorem li_et_al_theorem {m : ℕ} (hm : 1 ≤ m) (γ : ℝ)
    (π₀ : Equiv.Perm (Fin (pitfallNumVars m))) :
    let N := pitfallNumVars m
    let T := 4 * m * N + 2
    1 - Real.exp (-(m : ℝ)) ≤
      uniformProb (fun σ : Fin T → Equiv.Perm (Fin N) =>
        SolvedWithin .fullReset T (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ)) := by
  dsimp only
  have h0 := observation_partialReset_upper_const (C := 0) (k := 0) hm le_rfl γ π₀
  dsimp only at h0
  have hT_le : (2 * pitfallNumVars m + 1) ^ 0 + 4 * m * pitfallNumVars m + 1 ≤
      4 * m * pitfallNumVars m + 2 := by
    simp only [pow_zero]; omega
  have hmono := uniformProb_solvedWithin_mono_budget (.partialReset 0)
    (SolverState.init (pitfallFormula m) π₀ γ) hT_le
  have hbridge :
      uniformProb (fun σ : Fin (4 * m * pitfallNumVars m + 2) →
          Equiv.Perm (Fin (pitfallNumVars m)) =>
        SolvedWithin (.partialReset 0) (4 * m * pitfallNumVars m + 2)
          (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ)) ≤
      uniformProb (fun σ : Fin (4 * m * pitfallNumVars m + 2) →
          Equiv.Perm (Fin (pitfallNumVars m)) =>
        SolvedWithin .fullReset (4 * m * pitfallNumVars m + 2)
          (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ)) :=
    uniformProb_mono fun σ h => by
      simpa only [solvedWithin_iff, runSolver_partialReset_zero] using h
  exact le_trans (le_trans h0 hmono) hbridge

/-- **Observation (`obs:partial_upper`, `main.tex:255-257`, `O(log N)`-partial resets)**:
for any constant `C : ℕ`, any `m ≥ 1`, any `k ≤ C * Nat.log 2 (pitfallNumVars m)`, any `γ : ℝ`,
and any initial permutation `π₀`, CDCL+VSIDS+`k`-partial resets solves `pitfallFormula m` within
quasi-polynomial budget `(2 * N + 1) ^ (C * Nat.log 2 N) + 4 * m * N + 1` conflicts with
probability at least `1 - Real.exp (-m)`. -/
theorem observation_partialReset_upper_log {C m k : ℕ} (hm : 1 ≤ m)
    (hk : k ≤ C * Nat.log 2 (pitfallNumVars m)) (γ : ℝ)
    (π₀ : Equiv.Perm (Fin (pitfallNumVars m))) :
    let N := pitfallNumVars m
    let T := (2 * N + 1) ^ (C * Nat.log 2 N) + 4 * m * N + 1
    1 - Real.exp (-(m : ℝ)) ≤
      uniformProb (fun σ : Fin T → Equiv.Perm (Fin N) =>
        SolvedWithin (.partialReset k) T
          (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ)) :=
  observation_partialReset_upper_const hm hk γ π₀

/-- **Observation (`obs:partial_lower`, `main.tex:265-267`, `Ω(N)`-partial resets)**:
for every `m ≥ 4`, every `k ≥ hardCount m + 2 * m` (a linear `Ω(N)` fraction of `pitfallNumVars m`),
every decay `γ ∈ (0, 1]`, every reset stream `πs`, and every window budget `T` with
`(pitfallFormula m).length + T * pitfallNumVars m < 2 ^ (m / 24)`, CDCL+VSIDS+`k`-partial resets
solves `pitfallFormula m` within `T` conflicts with probability at most `(3 / 4) ^ (m - 2)`. -/
theorem observation_partialReset_lower {m k : ℕ} (hm : 4 ≤ m) (hk : hardCount m + 2 * m ≤ k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {T : ℕ} (hT : (pitfallFormula m).length + T * pitfallNumVars m < 2 ^ (m / 24))
    (πs : ℕ → Equiv.Perm (Fin (pitfallNumVars m))) :
    uniformProb (fun π₀ : Equiv.Perm (Fin (pitfallNumVars m)) =>
      SolvedWithin (.partialReset k) T (SolverState.init (pitfallFormula m) π₀ γ) πs) ≤
        (3 / 4 : ℝ) ^ (m - 2) := by
  refine le_trans (uniformProb_mono fun π₀ hsol => ?_) (uniformProb_no_pitfall_in_prefix_le hm)
  intro j
  by_contra hlt
  push Not at hlt
  rcases hsol with ⟨c, hres⟩
  have hclt : c < T := runSolver_unsat_lt hres
  have hlb := pitfall_lower_bound_of_prefix_trigger hm (Or.inr ⟨k, rfl, hk⟩) hγ0 hγ1 ⟨j, hlt⟩ hres
  have hmul : (c + 1) * pitfallNumVars m ≤ T * pitfallNumVars m :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Corollary 1 (`main.tex:248-250`)**: CDCL+VSIDS+restarts is exponentially weaker than
CDCL+VSIDS+full resets. For every polynomial budget `C * N ^ d` and every `γ ∈ (0, 1]`, there
exists `m₀` such that for every `m ≥ m₀`, on `pitfallFormula m` (`N = pitfallNumVars m`):
1. CDCL+VSIDS+full resets solves `pitfallFormula m` within polynomial time `4 * m * N + 2`
   conflicts with joint probability `≥ 1 - Real.exp (-m)`;
2. CDCL+VSIDS+restarts fails to solve `pitfallFormula m` within `C * N ^ d` conflicts except with
   exponentially small joint probability `≤ (3 / 4) ^ (m - 2)`. -/
theorem corollary_restarts_weaker_than_fullReset (C d : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let N := pitfallNumVars m
      let T_fast := 4 * m * N + 2
      let T_slow := C * N ^ d
      1 - Real.exp (-(m : ℝ)) ≤
        uniformProb (fun x : Equiv.Perm (Fin N) × (Fin T_fast → Equiv.Perm (Fin N)) =>
          SolvedWithin .fullReset T_fast
            (SolverState.init (pitfallFormula m) x.1 γ) (padStream x.2)) ∧
      uniformProb (fun x : Equiv.Perm (Fin N) × (Fin T_slow → Equiv.Perm (Fin N)) =>
        SolvedWithin .restart T_slow
          (SolverState.init (pitfallFormula m) x.1 γ) (padStream x.2)) ≤
          (3 / 4 : ℝ) ^ (m - 2) := by
  obtain ⟨m₀, hm4, hthresh⟩ := exists_threshold_poly_lt_pitfall_lower C d
  have hT_ok : ∀ m ≥ m₀, (pitfallFormula m).length +
      (C * (pitfallNumVars m) ^ d) * pitfallNumVars m < 2 ^ (m / 24) := fun m hm => by
    have h1 := hthresh m hm
    have h2 : C * (pitfallNumVars m) ^ d * pitfallNumVars m ≤
        (C * (pitfallNumVars m) ^ d + 1) * pitfallNumVars m :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  refine ⟨m₀, fun m hm => ?_⟩
  dsimp only
  have hm_ge4 : 4 ≤ m := le_trans hm4 hm
  have hm_ge1 : 1 ≤ m := by omega
  constructor
  · exact uniformProb_prod_ge
      (Q := fun π₀ σ => SolvedWithin .fullReset (4 * m * pitfallNumVars m + 2)
        (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ))
      fun π₀ => li_et_al_theorem hm_ge1 γ π₀
  · exact uniformProb_prod_le_fst
      (Q := fun π₀ σ => SolvedWithin .restart (C * (pitfallNumVars m) ^ d)
        (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ))
      fun σ => (vinyals_theorem hm_ge4 hγ0 hγ1 (hT_ok m hm) (padStream σ)).2.2

/-- **Corollary 2 (`main.tex:271-273`)**: there exists `k ∈ (0, N]` (specifically `k = 1`) such
that CDCL+VSIDS+restarts is exponentially weaker than CDCL+VSIDS+`k`-partial resets. -/
theorem corollary_restarts_weaker_than_partialReset (C d : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let N := pitfallNumVars m
      let T_fast := (2 * N + 1) + 4 * m * N + 1
      let T_slow := C * N ^ d
      ∃ k : ℕ, 0 < k ∧ k ≤ N ∧
        1 - Real.exp (-(m : ℝ)) ≤
          uniformProb (fun x : Equiv.Perm (Fin N) × (Fin T_fast → Equiv.Perm (Fin N)) =>
            SolvedWithin (.partialReset k) T_fast
              (SolverState.init (pitfallFormula m) x.1 γ) (padStream x.2)) ∧
        uniformProb (fun x : Equiv.Perm (Fin N) × (Fin T_slow → Equiv.Perm (Fin N)) =>
          SolvedWithin .restart T_slow
            (SolverState.init (pitfallFormula m) x.1 γ) (padStream x.2)) ≤
            (3 / 4 : ℝ) ^ (m - 2) := by
  obtain ⟨m₀, hm4, hthresh⟩ := exists_threshold_poly_lt_pitfall_lower C d
  refine ⟨m₀, fun m hm => ?_⟩
  dsimp only
  have hm_ge4 : 4 ≤ m := le_trans hm4 hm
  have hm_ge1 : 1 ≤ m := by omega
  have hN_ge1 : 1 ≤ pitfallNumVars m := by
    have h1 := pitfallNumVars_eq m; have h2 := hardCount_eq m; nlinarith
  have hT : (pitfallFormula m).length + (C * (pitfallNumVars m) ^ d) * pitfallNumVars m <
      2 ^ (m / 24) :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _) (hthresh m hm)
  refine ⟨1, Nat.zero_lt_one, hN_ge1, ?_, ?_⟩
  · exact uniformProb_prod_ge
      (Q := fun π₀ σ => SolvedWithin (.partialReset 1)
        ((2 * pitfallNumVars m + 1) + 4 * m * pitfallNumVars m + 1)
        (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ))
      fun π₀ => le_trans (observation_partialReset_upper_const (C := 1) hm_ge1 le_rfl γ π₀)
        (uniformProb_solvedWithin_mono_budget (.partialReset 1) _
          (le_of_eq (by rw [pow_one])))
  · exact uniformProb_prod_le_fst
      (Q := fun π₀ σ => SolvedWithin .restart (C * (pitfallNumVars m) ^ d)
        (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ))
      fun σ => (vinyals_theorem hm_ge4 hγ0 hγ1 hT (padStream σ)).2.2

/-- **Corollary 3 (`main.tex:275-277`)**: there exists `k ∈ (0, N]` (specifically
`k = hardCount m + 2 * m = Θ(N)`) such that CDCL+VSIDS+full resets is exponentially stronger than
CDCL+VSIDS+`k`-partial resets. -/
theorem corollary_fullReset_stronger_than_partialReset (C d : ℕ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let N := pitfallNumVars m
      let T_fast := 4 * m * N + 2
      let T_slow := C * N ^ d
      ∃ k : ℕ, 0 < k ∧ k ≤ N ∧
        1 - Real.exp (-(m : ℝ)) ≤
          uniformProb (fun x : Equiv.Perm (Fin N) × (Fin T_fast → Equiv.Perm (Fin N)) =>
            SolvedWithin .fullReset T_fast
              (SolverState.init (pitfallFormula m) x.1 γ) (padStream x.2)) ∧
        uniformProb (fun x : Equiv.Perm (Fin N) × (Fin T_slow → Equiv.Perm (Fin N)) =>
          SolvedWithin (.partialReset k) T_slow
            (SolverState.init (pitfallFormula m) x.1 γ) (padStream x.2)) ≤
            (3 / 4 : ℝ) ^ (m - 2) := by
  obtain ⟨m₀, hm4, hthresh⟩ := exists_threshold_poly_lt_pitfall_lower C d
  refine ⟨m₀, fun m hm => ?_⟩
  dsimp only
  have hm_ge4 : 4 ≤ m := le_trans hm4 hm
  have hm_ge1 : 1 ≤ m := by omega
  have hk_pos : 0 < hardCount m + 2 * m := by
    have := hardCount_eq m; nlinarith
  have hk_le : hardCount m + 2 * m ≤ pitfallNumVars m := by
    have := pitfallNumVars_eq m; omega
  have hT : (pitfallFormula m).length + (C * (pitfallNumVars m) ^ d) * pitfallNumVars m <
      2 ^ (m / 24) :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _) (hthresh m hm)
  refine ⟨hardCount m + 2 * m, hk_pos, hk_le, ?_, ?_⟩
  · exact uniformProb_prod_ge
      (Q := fun π₀ σ => SolvedWithin .fullReset (4 * m * pitfallNumVars m + 2)
        (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ))
      fun π₀ => li_et_al_theorem hm_ge1 γ π₀
  · exact uniformProb_prod_le_fst
      (Q := fun π₀ σ => SolvedWithin (.partialReset (hardCount m + 2 * m))
        (C * (pitfallNumVars m) ^ d)
        (SolverState.init (pitfallFormula m) π₀ γ) (padStream σ))
      fun σ => observation_partialReset_lower hm_ge4 le_rfl hγ0 hγ1 hT (padStream σ)

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

/-- Non-vacuity witness on the intended domain: at `m = 4` (with `48` variables, `hardCount 4 = 20`,
and MiniSat VSIDS decay `γ = 19 / 20 ∈ (0, 1]`), `pitfallFormula 4` is unsatisfiable with a
`17`-line resolution refutation, and the threshold `hardCount 4 + 2 * 4 = 28` lies strictly inside
`(0, 48]`. -/
theorem nonvacuity_pitfall_separation :
    pitfallNumVars 4 = 48 ∧
    hardCount 4 + 2 * 4 = 28 ∧
    (pitfallFormula 4).RefutableInSize 17 ∧
    ¬ (pitfallFormula 4).Satisfiable ∧
    (0 : ℝ) < 19 / 20 ∧ (19 / 20 : ℝ) ≤ 1 := by
  refine ⟨?_, ?_, pitfallFormula_refutableInSize 4, pitfallFormula_not_satisfiable 4,
    by norm_num, by norm_num⟩
  · rw [pitfallNumVars_eq, hardCount_eq]
  · rw [hardCount_eq]

end

end Papers.arxiv_2404_03753
