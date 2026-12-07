module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristen Mazur, Angelica M. Osorno,
   Constanze Roitzheim, Rekha Santhanam, Danika Van Niel, Valentina Zapata Castro, "Uniquely
   compatible transfer systems for cyclic groups of order $p^rq^s$", arXiv:2401.13523,
   https://arxiv.org/abs/2401.13523v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13523.ComponentShapes
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field

/-!
# Enumeration and Asymptotics of Lesser Simply Paired $C_{p^n}$-Transfer Systems

Classification, exact Catalan enumeration, closed-form rational and factorial formulas, small-$n$
proportion evaluations, and asymptotic limit as $n \to \infty$ for lesser simply paired transfer
systems on finite chains `Fin (n + 1)` and prime-power cyclic groups $C_{p^n}$ for
`arXiv:2401.13523v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_13523.chain_isConnected_iff_rel_zero_last`,
  `Papers.arxiv_2401_13523.chain_isLesserSimplyPaired_iff`,
  `Papers.arxiv_2401_13523.prime_pow_isLesserSimplyPaired_iff`: connectivity and lesser simply
  paired characterizations on `Fin (n + 1)` and cyclic groups of prime-power order $p^n$.
- `Papers.arxiv_2401_13523.natCard_transferSystem_prime_pow`,
  `Papers.arxiv_2401_13523.natCard_connected_transferSystem_prime_pow`,
  `Papers.arxiv_2401_13523.natCard_two_comp_bot_singleton_prime_pow`,
  `Papers.arxiv_2401_13523.natCard_lesserSimplyPaired_prime_pow`: Catalan enumerations of all,
  connected, two-component $\{e\}$-isolated, and lesser simply paired $C_{p^n}$-transfer systems.
- `Papers.arxiv_2401_13523.catalan_eq_factorial_rat`,
  `Papers.arxiv_2401_13523.catalan_add_pred_eq_rat`,
  `Papers.arxiv_2401_13523.catalan_add_pred_eq_factorial_rat`,
  `Papers.arxiv_2401_13523.catalan_add_pred_div_succ_eq_rat`,
  `Papers.arxiv_2401_13523.lesserSimplyPaired_proportion_prime_pow`,
  `Papers.arxiv_2401_13523.lesserSimplyPaired_proportion_prime_pow_real`: closed-form formulas
  for $\mathrm{Cat}(n) + \mathrm{Cat}(n - 1)$ and the lesser simply paired proportion.
- `Papers.arxiv_2401_13523.lspProportionRat`,
  `Papers.arxiv_2401_13523.lspProportionRat_exact_table`,
  `Papers.arxiv_2401_13523.lspProportionRat_rounded_table`,
  `Papers.arxiv_2401_13523.tendsto_lspProportion_atTop`,
  `Papers.arxiv_2401_13523.five_div_sixteen_eq_decimal`: exact and two-decimal rounded table
  proportions for $2 \le n \le 8$ and convergence to $5 / 16 = 0.3125$ as $n \to \infty$.

## Source correspondence

- Section 4, Remark 4.18 (`main.tex`, lines 2235–2245):
  `chain_isConnected_iff_rel_zero_last`, `chain_isLesserSimplyPaired_iff`,
  `prime_pow_isLesserSimplyPaired_iff`, `prime_pow_isLesserSimplyPaired_iff_natCard`,
  `connectedChainEquiv`, `natCard_connected_chain`, `twoCompZeroSingletonChainEquiv`,
  `natCard_two_comp_zero_singleton_chain`, `natCard_transferSystem_prime_pow`,
  `natCard_connected_transferSystem_prime_pow`, `natCard_two_comp_bot_singleton_prime_pow`,
  `natCard_lesserSimplyPaired_prime_pow`, `catalan_eq_factorial_rat`, `catalan_add_pred_eq_rat`,
  `catalan_add_pred_eq_factorial_rat`.
- Section 4, Remark 4.18 and Figure 14  (lines 2247–2265):
  `catalan_add_pred_div_succ_eq_rat`, `lesserSimplyPaired_proportion_prime_pow`,
  `lesserSimplyPaired_proportion_prime_pow_real`, `lspProportionRat`,
  `lspProportionRat_exact_table`, `lspProportionRat_rounded_table`,
  `tendsto_lspProportion_atTop`, `tendsto_catalan_lspProportion_atTop`,
  `five_div_sixteen_eq_decimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13523

open AlgebraicTopology

/-! ### 1. Classification of Lesser Simply Paired Systems on Chains and $C_{p^n}$ -/

section ChainClassification

private theorem chain_sameComponent_zero_iff {n : ℕ}
    (T : LatticeTransferSystem (Fin (n + 1))) (y : Fin (n + 1)) :
    LatticeSameComponent T 0 y ↔ T.rel 0 y := by
  refine ⟨fun h ↦ ?_, LatticeSameComponent.of_rel⟩
  rcases lattice_zigzag_span T h with ⟨z, hz0, hzy⟩
  exact le_antisymm (T.le_of_rel hz0) (Fin.zero_le z) ▸ hzy

/-- A transfer system $T$ on the finite chain `Fin (n + 1)` is connected if and only if it
contains the longest edge $0 \to n$. -/
theorem chain_isConnected_iff_rel_zero_last (n : ℕ) (T : LatticeTransferSystem (Fin (n + 1))) :
    LatticeIsConnected T ↔ T.rel 0 (Fin.last n) := by
  rw [latticeIsConnected_def, ← chain_sameComponent_zero_iff]
  refine ⟨fun h ↦ h 0 (Fin.last n), fun h x y ↦ ?_⟩
  have hrel := (chain_sameComponent_zero_iff T (Fin.last n)).mp h
  exact (LatticeSameComponent.of_rel
    (T.rel_of_le_of_rel (Fin.zero_le x) (Fin.le_last x) hrel)).symm.trans
    (LatticeSameComponent.of_rel (T.rel_of_le_of_rel (Fin.zero_le y) (Fin.le_last y) hrel))

private theorem chain_componentSet_zero_eq_singleton_iff {n : ℕ}
    (T : LatticeTransferSystem (Fin (n + 1))) :
    latticeComponentSet T 0 = {0} ↔ ∀ y : Fin (n + 1), T.rel 0 y → y = 0 := by
  refine ⟨fun h y hrel ↦ ?_, fun h ↦ Set.ext fun y ↦ ?_⟩
  · have hy : y ∈ latticeComponentSet T 0 :=
      (mem_latticeComponentSet_iff T).mpr (LatticeSameComponent.of_rel hrel)
    rwa [h, Set.mem_singleton_iff] at hy
  · rw [mem_latticeComponentSet_iff, chain_sameComponent_zero_iff, Set.mem_singleton_iff]
    exact ⟨h y, fun hy ↦ hy ▸ T.refl 0⟩

private theorem chain_sameComponent_last_upward {n : ℕ} (T : LatticeTransferSystem (Fin (n + 1)))
    {u v : Fin (n + 1)} (hu : LatticeSameComponent T u (Fin.last n)) (huv : u ≤ v) :
    LatticeSameComponent T v (Fin.last n) := by
  rcases lattice_zigzag_span T hu with ⟨z, hzu, hzlast⟩
  exact (LatticeSameComponent.of_rel_symm
    (T.rel_of_le_of_rel (le_trans (T.le_of_rel hzu) huv) (Fin.le_last v) hzlast)).trans
    (LatticeSameComponent.of_rel hzlast)

private theorem sameComponent_of_hull_rel {n : ℕ} {T : LatticeTransferSystem (Fin (n + 1))}
    {x y : Fin (n + 1)} (h : T.saturatedHull.rel x y) : LatticeSameComponent T x y :=
  (latticeSameComponent_iff_saturatedHull T x y).mpr (LatticeSameComponent.of_rel h)

private def addZeroPred {n : ℕ} (T : LatticeTransferSystem (Fin (n + 1)))
    (P : Fin (n + 1) → Prop) (hdown : ∀ {u v}, u ≤ v → P v → P u)
    (hhull : ∀ {u v}, P u → T.saturatedHull.rel u v → P v) :
    LatticeTransferSystem (Fin (n + 1)) :=
  LatticeTransferSystem.mk (fun x y ↦ T.saturatedHull.rel x y ∨ (x = 0 ∧ P y))
    (fun h ↦ h.elim T.saturatedHull.le_of_rel fun hx ↦ hx.1 ▸ Fin.zero_le _)
    (fun x ↦ Or.inl (T.saturatedHull.refl x))
    (by rintro x y z (hxy | ⟨rfl, hy⟩) hyz
        · exact hyz.elim (fun h ↦ Or.inl (T.saturatedHull.trans hxy h)) fun ⟨hy0, hz⟩ ↦
            Or.inr ⟨le_antisymm (hy0 ▸ T.saturatedHull.le_of_rel hxy) (Fin.zero_le _), hz⟩
        · exact Or.inr ⟨rfl, hyz.elim (hhull hy) And.right⟩)
    (by rintro x y z (hxy | ⟨rfl, hy⟩)
        · exact Or.inl (T.saturatedHull.res z hxy)
        · exact Or.inr ⟨le_antisymm inf_le_left (Fin.zero_le _), hdown inf_le_left hy⟩)

@[simp] private theorem addZeroPred_rel_iff {n : ℕ} (T : LatticeTransferSystem (Fin (n + 1)))
    (P : Fin (n + 1) → Prop) (hdown hhull) {x y : Fin (n + 1)} :
    (addZeroPred T P hdown hhull).rel x y ↔ T.saturatedHull.rel x y ∨ (x = 0 ∧ P y) :=
  LatticeTransferSystem.mk_rel _ _ _ _ _

private theorem le_addZeroPred {n : ℕ} (T : LatticeTransferSystem (Fin (n + 1)))
    (P : Fin (n + 1) → Prop) (hdown hhull) : T.saturatedHull ≤ addZeroPred T P hdown hhull :=
  LatticeTransferSystem.le_def.mpr fun _ _ h ↦ (addZeroPred_rel_iff _ _ _ _).mpr (Or.inl h)

private theorem eq_of_natCard_eq_two_aux {α : Type*} [Finite α] (h2 : Nat.card α = 2)
    {a b : α} (hab : a ≠ b) (x : α) : x = a ∨ x = b := by
  classical
  cases nonempty_fintype α; rw [Nat.card_eq_fintype_card] at h2
  by_contra hx; push Not at hx
  have hcard : ({x, a, b} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx.1, hx.2]),
      Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  have := Finset.card_le_univ ({x, a, b} : Finset α); omega

private theorem natCard_eq_two_of_two_cover {α : Type*} {a b : α} (hab : a ≠ b)
    (hcov : ∀ x : α, x = a ∨ x = b) : Nat.card α = 2 := by
  let f : Bool → α := fun t ↦ cond t b a
  have hbij : Function.Bijective f := ⟨fun t₁ t₂ h ↦ by
      cases t₁ <;> cases t₂ <;> simp [f, hab, hab.symm] at h ⊢,
    fun x ↦ (hcov x).elim (fun hx ↦ ⟨false, hx.symm⟩) (fun hx ↦ ⟨true, hx.symm⟩)⟩
  simpa using Nat.card_congr (Equiv.ofBijective f hbij).symm

/-- A transfer system $T$ on the finite chain `Fin (n + 1)` is lesser simply paired if and only if
either $T$ is connected or $T$ has exactly two connected components with the component of $0$
consisting solely of $\{0\}$. -/
theorem chain_isLesserSimplyPaired_iff (n : ℕ) (T : LatticeTransferSystem (Fin (n + 1))) :
    LatticeIsLesserSimplyPaired T ↔ LatticeIsConnected T ∨
      (Nat.card (LatticeComponent T) = 2 ∧ latticeComponentSet T 0 = {0}) := by
  refine ⟨fun hlsp ↦ ?_, fun h ↦ ?_⟩
  · by_cases hconn : LatticeIsConnected T
    · exact Or.inl hconn
    · refine Or.inr ?_
      rw [latticeIsLesserSimplyPaired_iff] at hlsp
      have hlsp' : ∀ T', T.saturatedHull ≤ T' ↔ T' = T.saturatedHull ∨ T' = ⊤ := fun T' ↦ by
        rw [← LatticeTransferSystem.isCompatiblePair_iff_saturatedHull_le, hlsp T']
      have hnot0last : ¬ LatticeSameComponent T 0 (Fin.last n) := fun h0last ↦
        hconn ((chain_isConnected_iff_rel_zero_last n T).mpr
          ((chain_sameComponent_zero_iff T (Fin.last n)).mp h0last))
      have h0sing : latticeComponentSet T 0 = {0} := by
        rw [chain_componentSet_zero_eq_singleton_iff]; intro m hmrel; by_contra hm0
        let T₁ := addZeroPred T (fun _ ↦ True) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
        rcases (hlsp' T₁).mp (le_addZeroPred T _ _ _) with heq | heq
        · have h1 : T₁.rel 0 (Fin.last n) :=
            (addZeroPred_rel_iff _ _ _ _).mpr (Or.inr ⟨rfl, trivial⟩)
          rw [heq] at h1; exact hnot0last (sameComponent_of_hull_rel h1)
        · have htop : T₁.rel m (Fin.last n) := by
            rw [heq, LatticeTransferSystem.top_rel_iff]; exact Fin.le_last m
          rcases (addZeroPred_rel_iff _ _ _ _).mp htop with hmhull | ⟨rfl, _⟩
          · exact hnot0last ((LatticeSameComponent.of_rel hmrel).trans
              (sameComponent_of_hull_rel hmhull))
          · exact hm0 rfl
      have hother : ∀ w : Fin (n + 1), w = 0 ∨ LatticeSameComponent T w (Fin.last n) := by
        intro w; by_contra hw; push Not at hw
        let T₂ := addZeroPred T (fun y ↦ ¬ LatticeSameComponent T y (Fin.last n))
          (fun huv hv hlast ↦ hv (chain_sameComponent_last_upward T hlast huv))
          (fun hu huv hlast ↦ hu ((sameComponent_of_hull_rel huv).trans hlast))
        rcases (hlsp' T₂).mp (le_addZeroPred T _ _ _) with heq | heq
        · have h2 : T₂.rel 0 w := (addZeroPred_rel_iff _ _ _ _).mpr (Or.inr ⟨rfl, hw.2⟩)
          rw [heq] at h2
          exact hw.1 ((chain_componentSet_zero_eq_singleton_iff T).mp h0sing w
            ((chain_sameComponent_zero_iff T w).mp (sameComponent_of_hull_rel h2)))
        · have htop : T₂.rel 0 (Fin.last n) := by
            rw [heq, LatticeTransferSystem.top_rel_iff]; exact Fin.zero_le _
          rcases (addZeroPred_rel_iff _ _ _ _).mp htop with hhull | ⟨_, hnotrefl⟩
          · exact hnot0last (sameComponent_of_hull_rel hhull)
          · exact hnotrefl (LatticeSameComponent.refl T (Fin.last n))
      have hne_mk : latticeComponentMk T 0 ≠ latticeComponentMk T (Fin.last n) := by
        rwa [ne_eq, latticeComponentMk_eq_iff]
      refine ⟨natCard_eq_two_of_two_cover hne_mk (LatticeComponent.ind T fun w ↦ ?_), h0sing⟩
      exact (hother w).imp (congrArg (latticeComponentMk T)) (latticeComponentMk_eq_iff T).mpr
  · rcases h with hconn | ⟨hcard, h0sing⟩
    · exact lattice_isLesserSimplyPaired_of_isConnected hconn
    · rw [latticeIsLesserSimplyPaired_iff]; intro T'
      rw [LatticeTransferSystem.isCompatiblePair_iff_saturatedHull_le]
      refine ⟨fun hle ↦ ?_, fun h ↦ h.elim (fun hr ↦ hr ▸ le_rfl) (fun hr ↦ hr ▸ le_top)⟩
      by_cases heq : T' = T.saturatedHull
      · exact Or.inl heq
      · refine Or.inr ?_
        have hex : ∃ x y : Fin (n + 1), T'.rel x y ∧ ¬ T.saturatedHull.rel x y := by
          by_contra hall; push Not at hall
          exact heq (LatticeTransferSystem.ext fun x y ↦ ⟨hall x y, T.saturatedHull.rel_mono hle⟩)
        rcases hex with ⟨x, y, hxy', hnotxy⟩
        have hnotconn : ¬ LatticeIsConnected T := by
          rw [latticeIsConnected_iff_natCard_eq_one, hcard]; decide
        have hne_mk : latticeComponentMk T 0 ≠ latticeComponentMk T (Fin.last n) := by
          rw [ne_eq, latticeComponentMk_eq_iff]
          exact fun h0last ↦ hnotconn ((chain_isConnected_iff_rel_zero_last n T).mpr
            ((chain_sameComponent_zero_iff T (Fin.last n)).mp h0last))
        have hcomp_nz : ∀ z : Fin (n + 1), z ≠ 0 → LatticeSameComponent T z (Fin.last n) :=
          fun z hz0 ↦ (eq_of_natCard_eq_two_aux hcard hne_mk (latticeComponentMk T z)).elim
            (fun hz ↦ absurd ((chain_componentSet_zero_eq_singleton_iff T).mp h0sing z
              ((chain_sameComponent_zero_iff T z).mp ((latticeComponentMk_eq_iff T).mp hz).symm))
              hz0)
            (latticeComponentMk_eq_iff T).mp
        have hx0 : x = 0 := by
          by_contra hx0
          have hy0 : y ≠ 0 := fun hy0 ↦ hx0 (le_antisymm (hy0 ▸ T'.le_of_rel hxy') (Fin.zero_le x))
          exact hnotxy (lattice_saturatedHull_rel_of_le_of_sameComponent T
            (T'.le_of_rel hxy') ((hcomp_nz x hx0).trans (hcomp_nz y hy0).symm))
        subst hx0
        have hy0 : y ≠ 0 := fun hy0 ↦ hnotxy (hy0 ▸ T.saturatedHull.refl 0)
        have h0last' : T'.rel 0 (Fin.last n) := T'.trans hxy'
          (T.saturatedHull.rel_mono hle (lattice_saturatedHull_rel_of_le_of_sameComponent T
            (Fin.le_last y) (hcomp_nz y hy0)))
        ext u v; rw [LatticeTransferSystem.top_rel_iff]; refine ⟨T'.le_of_rel, fun huv ↦ ?_⟩
        by_cases hu0 : u = 0
        · exact hu0 ▸ T'.rel_of_le_of_rel (Fin.zero_le v) (Fin.le_last v) h0last'
        · have hv0 : v ≠ 0 := fun hv0 ↦ hu0 (le_antisymm (hv0 ▸ huv) (Fin.zero_le u))
          exact T.saturatedHull.rel_mono hle (lattice_saturatedHull_rel_of_le_of_sameComponent T
            huv ((hcomp_nz u hu0).trans (hcomp_nz v hv0).symm))

section PrimePowerGroupClassification

variable {G : Type*} [Group G] [IsCyclic G]

/-- Under `transferSystemOrderIsoChain`, the zero component on `Fin (n + 1)` equals `{0}` if and
only if the component of the trivial subgroup $\bot$ equals $\{\bot\}$. -/
@[simp] theorem latticeComponentSet_zero_transferSystemOrderIsoChain_eq_singleton_iff {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (T : TransferSystem G) :
    latticeComponentSet (transferSystemOrderIsoChain hp hG T) 0 = {0} ↔ componentSet T ⊥ = {⊥} := by
  let e := IsCyclic.subgroupOrderIsoFin hp hG
  have he0 : ∀ H : Subgroup G, e H = 0 ↔ H = ⊥ := fun H ↦ by
    rw [← IsCyclic.subgroupOrderIsoFin_bot hp hG, e.injective.eq_iff]
  refine ⟨fun h ↦ Set.ext fun H ↦ ?_, fun h ↦ Set.ext fun i ↦ ?_⟩
  · rw [mem_componentSet_iff, ← sameComponent_bot_iff_chain_zero hp hG,
      ← mem_latticeComponentSet_iff, h, Set.mem_singleton_iff, he0, Set.mem_singleton_iff]
  · obtain ⟨H, rfl⟩ := e.surjective i
    rw [mem_latticeComponentSet_iff, sameComponent_bot_iff_chain_zero hp hG,
      ← mem_componentSet_iff, h, Set.mem_singleton_iff, ← he0, Set.mem_singleton_iff]

/-- A transfer system $T$ on a cyclic group $G$ of prime-power order $p^n$ is lesser simply paired
if and only if either $T$ is connected or $T$ has exactly two connected components with the
component of the trivial subgroup $\bot$ equal to $\{\bot\}$. -/
theorem prime_pow_isLesserSimplyPaired_iff {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (T : TransferSystem G) :
    IsLesserSimplyPaired T ↔
      IsConnected T ∨ (Nat.card (Component T) = 2 ∧ componentSet T ⊥ = {⊥}) := by
  rw [← latticeIsLesserSimplyPaired_transferSystemOrderIsoChain_iff hp hG,
    chain_isLesserSimplyPaired_iff, latticeIsConnected_transferSystemOrderIsoChain_iff hp hG,
    natCard_latticeComponent_transferSystemOrderIsoChain hp hG,
    latticeComponentSet_zero_transferSystemOrderIsoChain_eq_singleton_iff hp hG]

/-- Component-cardinality form of `prime_pow_isLesserSimplyPaired_iff`: $T$ is lesser simply
paired if and only if $T$ has one connected component, or two connected components with
$[\bot]_T = \{\bot\}$. -/
theorem prime_pow_isLesserSimplyPaired_iff_natCard {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (T : TransferSystem G) :
    IsLesserSimplyPaired T ↔ Nat.card (Component T) = 1 ∨
      (Nat.card (Component T) = 2 ∧ componentSet T ⊥ = {⊥}) := by
  rw [prime_pow_isLesserSimplyPaired_iff hp hG, isConnected_iff_natCard_component_eq_one]

end PrimePowerGroupClassification

end ChainClassification

/-! ### 2. Exact Catalan Enumerations on Chains and $C_{p^n}$ -/

section CatalanEnumeration

/-- Connected transfer systems on `Fin (m + 2)` correspond bijectively to arbitrary transfer
systems on `Fin (m + 1)` via restriction to $\{1, \dots, m + 1\}$. -/
def connectedChainEquiv (m : ℕ) :
    { T : LatticeTransferSystem (Fin (m + 2)) // LatticeIsConnected T } ≃
      LatticeTransferSystem (Fin (m + 1)) :=
  (Equiv.subtypeEquivRight (chain_isConnected_iff_rel_zero_last (m + 1))).trans
    (LatticeTransferSystem.finPivotEquiv m)

/-- The number of connected transfer systems on `Fin (n + 1)` is `catalan n`. -/
theorem natCard_connected_chain (n : ℕ) :
    Nat.card { T : LatticeTransferSystem (Fin (n + 1)) // LatticeIsConnected T } = catalan n := by
  cases n with
  | zero =>
    have hall : ∀ T : LatticeTransferSystem (Fin 1), LatticeIsConnected T := fun T ↦
      (chain_isConnected_iff_rel_zero_last 0 T).mpr (T.refl 0)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), LatticeTransferSystem.natCard_fin_one,
      catalan_zero]
  | succ m => rw [Nat.card_congr (connectedChainEquiv m), LatticeTransferSystem.natCard_fin m]

private theorem fin_succ_mono_aux (m : ℕ) : Monotone (Fin.succ : Fin (m + 1) → Fin (m + 2)) :=
  fun _ _ ↦ Fin.succ_le_succ_iff.mpr

private def zeroIsolatedExt {m : ℕ}
    (T' : LatticeTransferSystem (Fin (m + 1))) : LatticeTransferSystem (Fin (m + 2)) :=
  LatticeTransferSystem.mk
    (fun x y ↦ (x = 0 ∧ y = 0) ∨ ∃ a b : Fin (m + 1), x = a.succ ∧ y = b.succ ∧ T'.rel a b)
    (by rintro x y (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, h⟩)
        · exact le_rfl
        · exact Fin.succ_le_succ_iff.mpr (T'.le_of_rel h))
    (fun x ↦ Fin.cases (Or.inl ⟨rfl, rfl⟩) (fun a ↦ Or.inr ⟨a, a, rfl, rfl, T'.refl a⟩) x)
    (by rintro x y z (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩) hyz
        · rcases hyz with ⟨_, rfl⟩ | ⟨b', _, h0, _, _⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact absurd h0.symm (Fin.succ_ne_zero b')
        · rcases hyz with ⟨h0, _⟩ | ⟨b', c, hbb', rfl, hbc⟩
          · exact absurd h0 (Fin.succ_ne_zero b)
          · cases Fin.succ_injective _ hbb'; exact Or.inr ⟨a, c, rfl, rfl, T'.trans hab hbc⟩)
    (by intro x y z hxy
        refine Fin.cases (Or.inl ⟨le_antisymm inf_le_right (Fin.zero_le _),
          le_antisymm inf_le_right (Fin.zero_le _)⟩) (fun c ↦ ?_) z
        rcases hxy with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
        · exact Or.inl ⟨le_antisymm inf_le_left (Fin.zero_le _),
            le_antisymm inf_le_left (Fin.zero_le _)⟩
        · rw [← (fin_succ_mono_aux m).map_inf, ← (fin_succ_mono_aux m).map_inf]
          exact Or.inr ⟨a ⊓ c, b ⊓ c, rfl, rfl, T'.res c hab⟩)

@[simp] private theorem zeroIsolatedExt_rel_iff {m : ℕ}
    (T' : LatticeTransferSystem (Fin (m + 1))) {x y : Fin (m + 2)} :
    (zeroIsolatedExt T').rel x y ↔
      (x = 0 ∧ y = 0) ∨ ∃ a b : Fin (m + 1), x = a.succ ∧ y = b.succ ∧ T'.rel a b :=
  LatticeTransferSystem.mk_rel _ _ _ _ _

private theorem zeroIsolatedExt_componentSet_zero {m : ℕ}
    (T' : LatticeTransferSystem (Fin (m + 1))) :
    latticeComponentSet (zeroIsolatedExt T') 0 = {0} := by
  rw [chain_componentSet_zero_eq_singleton_iff]; intro y hy
  rcases (zeroIsolatedExt_rel_iff T').mp hy with ⟨_, rfl⟩ | ⟨a, _, h0, _, _⟩
  · rfl
  · exact absurd h0.symm (Fin.succ_ne_zero a)

private theorem zeroIsolatedExt_rel_succ_iff {m : ℕ}
    (T' : LatticeTransferSystem (Fin (m + 1))) {a b : Fin (m + 1)} :
    (zeroIsolatedExt T').rel a.succ b.succ ↔ T'.rel a b := by
  simp only [zeroIsolatedExt_rel_iff, Fin.succ_ne_zero, false_and, false_or, Fin.succ_inj]
  exact ⟨fun ⟨_, _, rfl, rfl, h⟩ ↦ h, fun h ↦ ⟨a, b, rfl, rfl, h⟩⟩

private theorem zeroIsolatedExt_sameComponent_succ_iff {m : ℕ}
    (T' : LatticeTransferSystem (Fin (m + 1))) {a b : Fin (m + 1)} :
    LatticeSameComponent (zeroIsolatedExt T') a.succ b.succ ↔ LatticeSameComponent T' a b := by
  rw [latticeSameComponent_iff_exists_span, latticeSameComponent_iff_exists_span]
  refine ⟨?_, fun ⟨c, hca, hcb⟩ ↦ ⟨c.succ, (zeroIsolatedExt_rel_succ_iff T').mpr hca,
    (zeroIsolatedExt_rel_succ_iff T').mpr hcb⟩⟩
  rintro ⟨z, hza, hzb⟩
  refine Fin.cases (fun h0a _ ↦ absurd ((chain_componentSet_zero_eq_singleton_iff _).mp
    (zeroIsolatedExt_componentSet_zero T') a.succ h0a) (Fin.succ_ne_zero a))
    (fun c hca hcb ↦ ⟨c, (zeroIsolatedExt_rel_succ_iff T').mp hca,
      (zeroIsolatedExt_rel_succ_iff T').mp hcb⟩) z hza hzb

private def finZeroIsolatedEquiv (m : ℕ) :
    { T : LatticeTransferSystem (Fin (m + 2)) // latticeComponentSet T 0 = {0} } ≃
      LatticeTransferSystem (Fin (m + 1)) where
  toFun T := LatticeTransferSystem.mk (fun a b ↦ T.1.rel a.succ b.succ)
    (fun h ↦ Fin.succ_le_succ_iff.mp (T.1.le_of_rel h)) (fun a ↦ T.1.refl a.succ) T.1.trans
    (fun c h ↦ by
      rw [(fin_succ_mono_aux m).map_inf, (fin_succ_mono_aux m).map_inf]; exact T.1.res c.succ h)
  invFun T' := ⟨zeroIsolatedExt T', zeroIsolatedExt_componentSet_zero T'⟩
  left_inv := by
    rintro ⟨T, hT⟩; apply Subtype.ext; ext x y
    simp only [zeroIsolatedExt_rel_iff, LatticeTransferSystem.mk_rel]
    refine ⟨fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ hx.symm ▸ hy.symm ▸ T.refl 0)
        fun ⟨_, _, hx, hy, h⟩ ↦ hx.symm ▸ hy.symm ▸ h,
      fun hxy ↦ Fin.cases (fun h0y ↦ Or.inl
        ⟨rfl, (chain_componentSet_zero_eq_singleton_iff T).mp hT y h0y⟩) (fun a hay ↦ ?_) x hxy⟩
    exact Fin.cases (fun ha0 ↦ absurd (le_antisymm (T.le_of_rel ha0) (Fin.zero_le _))
      (Fin.succ_ne_zero a)) (fun b hab ↦ Or.inr ⟨a, b, rfl, rfl, hab⟩) y hay
  right_inv T' := LatticeTransferSystem.ext fun a b ↦ by
    rw [LatticeTransferSystem.mk_rel, zeroIsolatedExt_rel_succ_iff]

private theorem natCard_component_zeroIsolatedExt_eq_two_iff {m : ℕ}
    (T' : LatticeTransferSystem (Fin (m + 1))) :
    Nat.card (LatticeComponent (zeroIsolatedExt T')) = 2 ↔ LatticeIsConnected T' := by
  have hnot0 : ∀ a : Fin (m + 1), ¬ LatticeSameComponent (zeroIsolatedExt T') 0 a.succ :=
    fun a h ↦ Fin.succ_ne_zero a ((chain_componentSet_zero_eq_singleton_iff _).mp
      (zeroIsolatedExt_componentSet_zero T') a.succ ((chain_sameComponent_zero_iff _ _).mp h))
  have hne_mk : latticeComponentMk (zeroIsolatedExt T') 0 ≠
      latticeComponentMk (zeroIsolatedExt T') (Fin.last m).succ := by
    rw [ne_eq, latticeComponentMk_eq_iff]; exact hnot0 (Fin.last m)
  refine ⟨fun hcard ↦ ?_, fun hconn ↦ ?_⟩
  · rw [latticeIsConnected_def]
    have hto_last : ∀ a : Fin (m + 1), LatticeSameComponent T' a (Fin.last m) := fun a ↦
      (eq_of_natCard_eq_two_aux hcard hne_mk
        (latticeComponentMk (zeroIsolatedExt T') a.succ)).elim
        (fun ha ↦ absurd ((latticeComponentMk_eq_iff _).mp ha).symm (hnot0 a))
        fun ha ↦ (zeroIsolatedExt_sameComponent_succ_iff T').mp
          ((latticeComponentMk_eq_iff _).mp ha)
    exact fun a b ↦ (hto_last a).trans (hto_last b).symm
  · refine natCard_eq_two_of_two_cover hne_mk (LatticeComponent.ind _ fun x ↦ ?_)
    exact Fin.cases (Or.inl rfl) (fun a ↦ Or.inr ((latticeComponentMk_eq_iff _).mpr
      ((zeroIsolatedExt_sameComponent_succ_iff T').mpr
        ((latticeIsConnected_def T').mp hconn a (Fin.last m))))) x

/-- Two-component transfer systems on `Fin (m + 2)` whose zero component is `{0}` correspond
bijectively to connected transfer systems on `Fin (m + 1)`. -/
noncomputable def twoCompZeroSingletonChainEquiv (m : ℕ) :
    { T : LatticeTransferSystem (Fin (m + 2)) //
        Nat.card (LatticeComponent T) = 2 ∧ latticeComponentSet T 0 = {0} } ≃
      { T' : LatticeTransferSystem (Fin (m + 1)) // LatticeIsConnected T' } :=
  ((Equiv.subtypeEquivRight fun _ ↦ and_comm).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun T : LatticeTransferSystem (Fin (m + 2)) ↦ latticeComponentSet T 0 = {0})
      (fun T ↦ Nat.card (LatticeComponent T) = 2)).symm).trans
    (Equiv.subtypeEquiv (finZeroIsolatedEquiv m) fun T ↦ by
      have h := natCard_component_zeroIsolatedExt_eq_two_iff (finZeroIsolatedEquiv m T)
      have heq : zeroIsolatedExt (finZeroIsolatedEquiv m T) = T.1 :=
        congrArg Subtype.val ((finZeroIsolatedEquiv m).symm_apply_apply T)
      rwa [heq] at h)

/-- For $n \ge 1$, the number of two-component transfer systems on `Fin (n + 1)` whose zero
component is `{0}` equals `catalan (n - 1)`. -/
theorem natCard_two_comp_zero_singleton_chain {n : ℕ} (hn : 1 ≤ n) :
    Nat.card { T : LatticeTransferSystem (Fin (n + 1)) //
        Nat.card (LatticeComponent T) = 2 ∧ latticeComponentSet T 0 = {0} } = catalan (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using (Nat.card_congr (twoCompZeroSingletonChainEquiv m)).trans (natCard_connected_chain m)

section PrimePowerGroupEnumeration

variable {G : Type*} [Group G] [IsCyclic G]

/-- The total number of transfer systems on a cyclic group $G$ of prime-power order $p^n$ is
$\mathrm{Cat}(n + 1)$. -/
theorem natCard_transferSystem_prime_pow {p n : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    Nat.card (TransferSystem G) = catalan (n + 1) :=
  (Nat.card_congr (transferSystemOrderIsoChain hp hG).toEquiv).trans
    (LatticeTransferSystem.natCard_fin n)

/-- The number of connected transfer systems on a cyclic group $G$ of prime-power order $p^n$ is
$\mathrm{Cat}(n)$. -/
theorem natCard_connected_transferSystem_prime_pow {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    Nat.card { T : TransferSystem G // IsConnected T } = catalan n := by
  let e : { T : TransferSystem G // IsConnected T } ≃
      { T' : LatticeTransferSystem (Fin (n + 1)) // LatticeIsConnected T' } :=
    Equiv.subtypeEquiv (transferSystemOrderIsoChain hp hG).toEquiv fun T ↦
      (latticeIsConnected_transferSystemOrderIsoChain_iff hp hG T).symm
  exact (Nat.card_congr e).trans (natCard_connected_chain n)

/-- For $n \ge 1$, the number of transfer systems on a cyclic group $G$ of prime-power order $p^n$
having exactly two connected components and $[\bot]_T = \{\bot\}$ is $\mathrm{Cat}(n - 1)$. -/
theorem natCard_two_comp_bot_singleton_prime_pow {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (hn : 1 ≤ n) :
    Nat.card { T : TransferSystem G //
        Nat.card (Component T) = 2 ∧ componentSet T ⊥ = {⊥} } = catalan (n - 1) := by
  let e : { T : TransferSystem G // Nat.card (Component T) = 2 ∧ componentSet T ⊥ = {⊥} } ≃
      { T' : LatticeTransferSystem (Fin (n + 1)) //
        Nat.card (LatticeComponent T') = 2 ∧ latticeComponentSet T' 0 = {0} } :=
    Equiv.subtypeEquiv (transferSystemOrderIsoChain hp hG).toEquiv fun T ↦ by
      rw [RelIso.coe_fn_toEquiv, natCard_latticeComponent_transferSystemOrderIsoChain hp hG,
        latticeComponentSet_zero_transferSystemOrderIsoChain_eq_singleton_iff hp hG]
  exact (Nat.card_congr e).trans (natCard_two_comp_zero_singleton_chain hn)

private noncomputable def subtypeOrDisjointEquiv {α : Type*} {P Q : α → Prop}
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    { x : α // P x ∨ Q x } ≃ { x : α // P x } ⊕ { x : α // Q x } := by
  classical
  exact { toFun := fun x ↦ if hP : P x.1 then Sum.inl ⟨x.1, hP⟩
            else Sum.inr ⟨x.1, x.2.resolve_left hP⟩
          invFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩)
          left_inv := fun x ↦ by by_cases hP : P x.1 <;> simp [hP]
          right_inv := fun s ↦ by
            rcases s with ⟨x, hP⟩ | ⟨x, hQ⟩
            · simp [hP]
            · simp [show ¬ P x from fun hP ↦ hdisj x ⟨hP, hQ⟩] }

/-- For $n \ge 1$, the number of lesser simply paired transfer systems on a cyclic group $G$ of
prime-power order $p^n$ is $\mathrm{Cat}(n) + \mathrm{Cat}(n - 1)$. -/
theorem natCard_lesserSimplyPaired_prime_pow {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (hn : 1 ≤ n) :
    Nat.card { T : TransferSystem G // IsLesserSimplyPaired T } = catalan n + catalan (n - 1) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero n hp.ne_zero)
  have hdisj : ∀ T : TransferSystem G,
      ¬ (IsConnected T ∧ (Nat.card (Component T) = 2 ∧ componentSet T ⊥ = {⊥})) := fun T h ↦ by
    have := (isConnected_iff_natCard_component_eq_one T).mp h.1; omega
  let e := (Equiv.subtypeEquivRight (prime_pow_isLesserSimplyPaired_iff hp hG)).trans
    (subtypeOrDisjointEquiv hdisj)
  rw [Nat.card_congr e, Nat.card_sum, natCard_connected_transferSystem_prime_pow hp hG,
    natCard_two_comp_bot_singleton_prime_pow hp hG hn]

end PrimePowerGroupEnumeration

end CatalanEnumeration

/-! ### 3. Closed-Form Algebraic Identities, Proportion Formula, Small-$n$ Table, and Limit -/

section ProportionAndAsymptotics

private theorem succ_two_mul_catalan_succ (m : ℕ) :
    (m + 2) * catalan (m + 1) = 2 * (2 * m + 1) * catalan m := by
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) ?_
  calc (m + 1) * ((m + 2) * catalan (m + 1))
      = (m + 1) * (m + 1).centralBinom := by rw [succ_mul_catalan_eq_centralBinom]
    _ = 2 * (2 * m + 1) * m.centralBinom := Nat.succ_mul_centralBinom_succ m
    _ = (m + 1) * (2 * (2 * m + 1) * catalan m) := by
        rw [← succ_mul_catalan_eq_centralBinom]; ring

private theorem catalan_mul_factorials (n : ℕ) :
    catalan n * (n + 1).factorial * n.factorial = (2 * n).factorial := by
  calc catalan n * (n + 1).factorial * n.factorial
      = ((n + 1) * catalan n) * n.factorial * n.factorial := by rw [Nat.factorial_succ]; ring
    _ = (2 * n).choose n * n.factorial * (2 * n - n).factorial := by
        rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose, Nat.two_mul,
          Nat.add_sub_cancel]
    _ = (2 * n).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)

private theorem catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := fun h ↦
  Nat.centralBinom_ne_zero n ((succ_mul_catalan_eq_centralBinom n).symm.trans (by rw [h, mul_zero]))

/-- Factorial formula for the $n$-th Catalan number over $\mathbb{Q}$:
$\mathrm{Cat}(n) = \frac{(2n)!}{(n + 1)!\, n!}$. -/
theorem catalan_eq_factorial_rat (n : ℕ) :
    (catalan n : ℚ) = ((2 * n).factorial : ℚ) / (((n + 1).factorial : ℚ) * (n.factorial : ℚ)) := by
  have hden : (((n + 1).factorial : ℚ) * (n.factorial : ℚ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hden]
  have hrat : ((catalan n * (n + 1).factorial * n.factorial : ℕ) : ℚ) = ((2 * n).factorial : ℚ) :=
    congrArg Nat.cast (catalan_mul_factorials n)
  push_cast at hrat; linarith

/-- Closed-form ratio expressing $\mathrm{Cat}(n) + \mathrm{Cat}(n - 1)$ as a rational multiple of
$\mathrm{Cat}(n)$ for $n \ge 1$. -/
theorem catalan_add_pred_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    (catalan n + catalan (n - 1) : ℚ) =
      (5 * (n : ℚ) - 1) / (4 * (n : ℚ) - 2) * (catalan n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrec : ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) = 2 * (2 * (m : ℚ) + 1) * (catalan m : ℚ) := by
    exact_mod_cast succ_two_mul_catalan_succ m
  simp only [Nat.add_sub_cancel]; push_cast
  rw [div_mul_eq_mul_div, eq_div_iff (show 4 * ((m : ℚ) + 1) - 2 ≠ 0 by linarith)]; linarith

/-- Closed-form factorial identity for $\mathrm{Cat}(n) + \mathrm{Cat}(n - 1)$ for $n \ge 1$:
$\mathrm{Cat}(n) + \mathrm{Cat}(n - 1) = \frac{(5n - 1)(2n - 2)!}{(n - 1)!\, (n + 1)!}$. -/
theorem catalan_add_pred_eq_factorial_rat {n : ℕ} (hn : 1 ≤ n) :
    (catalan n + catalan (n - 1) : ℚ) = (5 * (n : ℚ) - 1) * ((2 * n - 2).factorial : ℚ) /
      (((n - 1).factorial : ℚ) * ((n + 1).factorial : ℚ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, show 2 * (m + 1) - 2 = 2 * m by omega]
  have hrec : ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) = 2 * (2 * (m : ℚ) + 1) * (catalan m : ℚ) := by
    exact_mod_cast succ_two_mul_catalan_succ m
  have hfac : (catalan m : ℚ) * ((m + 1).factorial : ℚ) * (m.factorial : ℚ) =
      ((2 * m).factorial : ℚ) := by exact_mod_cast catalan_mul_factorials m
  have hsucc_fac : ((m + 1 + 1).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ (m + 1)
  have hden : (m.factorial : ℚ) * ((m + 1 + 1).factorial : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hden, hsucc_fac]; push_cast
  calc ((catalan (m + 1) : ℚ) + (catalan m : ℚ)) *
        ((m.factorial : ℚ) * (((m : ℚ) + 2) * ((m + 1).factorial : ℚ)))
      = (((m : ℚ) + 2) * (catalan (m + 1) : ℚ) + ((m : ℚ) + 2) * (catalan m : ℚ)) *
          ((m + 1).factorial : ℚ) * (m.factorial : ℚ) := by ring
    _ = (5 * ((m : ℚ) + 1) - 1) *
          ((catalan m : ℚ) * ((m + 1).factorial : ℚ) * (m.factorial : ℚ)) := by rw [hrec]; ring
    _ = (5 * ((m : ℚ) + 1) - 1) * ((2 * m).factorial : ℚ) := by rw [hfac]

/-- Closed-form rational formula for the Catalan ratio
$\frac{\mathrm{Cat}(n) + \mathrm{Cat}(n - 1)}{\mathrm{Cat}(n + 1)}$ for $n \ge 1$. -/
theorem catalan_add_pred_div_succ_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    ((catalan n + catalan (n - 1) : ℚ)) / (catalan (n + 1) : ℚ) =
      (5 * (n : ℚ) ^ 2 + 9 * (n : ℚ) - 2) / (16 * (n : ℚ) ^ 2 - 4) := by
  have hcat_ne : (catalan (n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_ne_zero (n + 1))
  have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hrec : ((n : ℚ) + 2) * (catalan (n + 1) : ℚ) = 2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by
    exact_mod_cast succ_two_mul_catalan_succ n
  have hadd' : (4 * (n : ℚ) - 2) * (catalan n + catalan (n - 1) : ℚ) =
      (5 * (n : ℚ) - 1) * (catalan n : ℚ) := by
    rw [catalan_add_pred_eq_rat hn]; field_simp [show 4 * (n : ℚ) - 2 ≠ 0 by linarith]
  rw [div_eq_div_iff hcat_ne (by nlinarith)]
  calc (catalan n + catalan (n - 1) : ℚ) * (16 * (n : ℚ) ^ 2 - 4)
      = 2 * (2 * (n : ℚ) + 1) * ((4 * (n : ℚ) - 2) * (catalan n + catalan (n - 1) : ℚ)) := by ring
    _ = (5 * (n : ℚ) - 1) * (2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ)) := by rw [hadd']; ring
    _ = (5 * (n : ℚ) - 1) * (((n : ℚ) + 2) * (catalan (n + 1) : ℚ)) := by rw [← hrec]
    _ = (5 * (n : ℚ) ^ 2 + 9 * (n : ℚ) - 2) * (catalan (n + 1) : ℚ) := by ring

/-- Exact rational proportion of $C_{p^n}$-transfer systems that are lesser simply paired for
$n \ge 1$. -/
theorem lesserSimplyPaired_proportion_prime_pow {G : Type*} [Group G] [IsCyclic G] {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (hn : 1 ≤ n) :
    (Nat.card { T : TransferSystem G // IsLesserSimplyPaired T } : ℚ) /
        (Nat.card (TransferSystem G) : ℚ) =
      (5 * (n : ℚ) ^ 2 + 9 * (n : ℚ) - 2) / (16 * (n : ℚ) ^ 2 - 4) := by
  rw [natCard_lesserSimplyPaired_prime_pow hp hG hn, natCard_transferSystem_prime_pow hp hG]
  push_cast; exact catalan_add_pred_div_succ_eq_rat hn

/-- Real-valued proportion of $C_{p^n}$-transfer systems that are lesser simply paired for
$n \ge 1$. -/
theorem lesserSimplyPaired_proportion_prime_pow_real {G : Type*} [Group G] [IsCyclic G] {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (hn : 1 ≤ n) :
    (Nat.card { T : TransferSystem G // IsLesserSimplyPaired T } : ℝ) /
        (Nat.card (TransferSystem G) : ℝ) =
      (5 * (n : ℝ) ^ 2 + 9 * (n : ℝ) - 2) / (16 * (n : ℝ) ^ 2 - 4) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (lesserSimplyPaired_proportion_prime_pow hp hG hn)
  push_cast at h; exact h

/-- Rational proportion function $\frac{5n^2 + 9n - 2}{16n^2 - 4}$ giving the fraction of lesser
simply paired $C_{p^n}$-transfer systems for $n \ge 1$. -/
def lspProportionRat (n : ℕ) : ℚ := (5 * (n : ℚ) ^ 2 + 9 * (n : ℚ) - 2) / (16 * (n : ℚ) ^ 2 - 4)

/-- Unapplied definition of `lspProportionRat`. -/
theorem lspProportionRat_def :
    lspProportionRat = fun n : ℕ ↦
      (5 * (n : ℚ) ^ 2 + 9 * (n : ℚ) - 2) / (16 * (n : ℚ) ^ 2 - 4) := by rfl

/-- Evaluation formula for `lspProportionRat`. -/
@[simp] theorem lspProportionRat_apply (n : ℕ) :
    lspProportionRat n = (5 * (n : ℚ) ^ 2 + 9 * (n : ℚ) - 2) / (16 * (n : ℚ) ^ 2 - 4) := by rfl

/-- Exact reduced rational values of `lspProportionRat n` for $2 \le n \le 8$:
$3/5$, $1/2$, $19/42$, $14/33$, $58/143$, $51/130$, and $13/34$. -/
theorem lspProportionRat_exact_table :
    lspProportionRat 2 = 3 / 5 ∧ lspProportionRat 3 = 1 / 2 ∧ lspProportionRat 4 = 19 / 42 ∧
      lspProportionRat 5 = 14 / 33 ∧ lspProportionRat 6 = 58 / 143 ∧
      lspProportionRat 7 = 51 / 130 ∧ lspProportionRat 8 = 13 / 34 := by
  simp only [lspProportionRat_apply]; norm_num

/-- Verification of the two-decimal-place rounded proportions $0.6$, $0.5$, $0.45$, $0.42$,
$0.41$, $0.39$, and $0.38$ for $2 \le n \le 8$, each within strictly less than $0.005 = 1 / 200$
of the exact proportion `lspProportionRat n`. -/
theorem lspProportionRat_rounded_table :
    lspProportionRat 2 = (0.6 : ℚ) ∧ lspProportionRat 3 = (0.5 : ℚ) ∧
      |lspProportionRat 4 - (0.45 : ℚ)| < 1 / 200 ∧ |lspProportionRat 5 - (0.42 : ℚ)| < 1 / 200 ∧
      |lspProportionRat 6 - (0.41 : ℚ)| < 1 / 200 ∧ |lspProportionRat 7 - (0.39 : ℚ)| < 1 / 200 ∧
      |lspProportionRat 8 - (0.38 : ℚ)| < 1 / 200 := by
  simp only [lspProportionRat_apply]; norm_num

/-- As $n \to \infty$, the proportion $\frac{5n^2 + 9n - 2}{16n^2 - 4}$ of $C_{p^n}$-transfer
systems that are lesser simply paired converges to $5 / 16$. -/
theorem tendsto_lspProportion_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ (5 * (n : ℝ) ^ 2 + 9 * (n : ℝ) - 2) / (16 * (n : ℝ) ^ 2 - 4))
      Filter.atTop (nhds (5 / 16 : ℝ)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsq : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 2
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ 5 + 9 * ((1 : ℝ) / (n : ℝ)) - 2 * ((1 : ℝ) / (n : ℝ)) ^ 2)
      Filter.atTop (nhds (5 : ℝ)) := by
    simpa using (tendsto_const_nhds.add (hinv.const_mul 9)).sub (hsq.const_mul 2)
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ 16 - 4 * ((1 : ℝ) / (n : ℝ)) ^ 2) Filter.atTop (nhds (16 : ℝ)) := by
    simpa using tendsto_const_nhds.sub (hsq.const_mul 4)
  refine (hnum.div hden (by norm_num)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [Pi.div_apply]; field_simp [Nat.cast_ne_zero.mpr (show n ≠ 0 by omega)]

/-- As $n \to \infty$, the Catalan proportion
$\frac{\mathrm{Cat}(n) + \mathrm{Cat}(n - 1)}{\mathrm{Cat}(n + 1)}$ converges to $5 / 16$. -/
theorem tendsto_catalan_lspProportion_atTop :
    Filter.Tendsto (fun n : ℕ ↦ ((catalan n + catalan (n - 1) : ℝ)) / (catalan (n + 1) : ℝ))
      Filter.atTop (nhds (5 / 16 : ℝ)) := by
  refine tendsto_lspProportion_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h := congrArg (Rat.cast : ℚ → ℝ) (catalan_add_pred_div_succ_eq_rat hn)
  push_cast at h; exact h.symm

/-- Exact decimal identity $5 / 16 = 0.3125$ over $\mathbb{R}$. -/
theorem five_div_sixteen_eq_decimal : (5 / 16 : ℝ) = (0.3125 : ℝ) := by norm_num

/-- Concrete non-vacuity check on $C_4 \cong \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ of
order $2^2$: there are $5$ transfer systems in total, $3$ of which are lesser simply paired,
giving proportion $3 / 5 = 0.6$. -/
theorem zmod_four_lesserSimplyPaired_counts :
    Nat.card (TransferSystem (Multiplicative (ZMod 4))) = 5 ∧
      Nat.card { T : TransferSystem (Multiplicative (ZMod 4)) // IsLesserSimplyPaired T } = 3 ∧
      (Nat.card { T : TransferSystem (Multiplicative (ZMod 4)) // IsLesserSimplyPaired T } : ℚ) /
        (Nat.card (TransferSystem (Multiplicative (ZMod 4))) : ℚ) = (0.6 : ℚ) := by
  have hG : Nat.card (Multiplicative (ZMod 4)) = 2 ^ 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 4)
  have htot := natCard_transferSystem_prime_pow Nat.prime_two hG
  have hlsp := natCard_lesserSimplyPaired_prime_pow Nat.prime_two hG (by decide)
  have hprop := lesserSimplyPaired_proportion_prime_pow Nat.prime_two hG (by decide)
  rw [catalan_three] at htot; rw [catalan_two, catalan_one] at hlsp
  refine ⟨htot, hlsp, ?_⟩; rw [hprop]; norm_num

end ProportionAndAsymptotics

end Papers.arxiv_2401_13523
